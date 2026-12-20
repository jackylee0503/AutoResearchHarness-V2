"""④ Sprint, gate calls and upward assembly (design §3.1, §4).

A leaf's proof comes from the Lean agent; a split node's proof is assembled by the runner from
its children's proofs and its skeleton. Both are judged by the gate, nothing else.
"""

from __future__ import annotations

import json
import re
from dataclasses import replace
from typing import Any

from harness.core.hashing import sha256_bytes
from harness.core.schemas import (
    CacheEntry,
    EventKind,
    FailureKind,
    NodeStatus,
    PaperVerdict,
    RegisterPacket,
    RootKind,
    ViolationKind,
)
from harness.dag.assembly import AssemblyError, assemble_parent_proof, full_stmt
from harness.dag.workspace import (
    Snapshot,
    out_of_scope_writes,
    prepare_attempt,
    rollback,
    snapshot,
)
from harness.gate_client import GateResult
from harness.memory.layers import build_register_packet
from harness.memory.ssd import SSDState
from harness.pools.router import NoPoolAvailable
from harness.roles import AgentCallError, run_prover
from harness.runner_base import RunnerBase


SPLIT_REQUEST_RE = re.compile(r"^\s*SPLIT_REQUEST:\s*(.+?)\s*$", re.MULTILINE)
EMPTY_ATTEMPT_ERROR = (
    "Attempt.lean is empty: no proof was written, so the gate was not run. Write a complete proof "
    "of the target, or leave the file empty and end your reply with a SPLIT_REQUEST line."
)


def parse_split_request(raw: str | None) -> list[str] | None:
    """Pieces named on the prover's last `SPLIT_REQUEST:` line, or None if there is none.

    The line should carry a JSON list of sub-goals; any other text counts as one piece.
    """
    if not isinstance(raw, str):
        return None
    found = SPLIT_REQUEST_RE.findall(raw)
    if not found:
        return None
    text = found[-1]
    try:
        loaded = json.loads(text)
    except json.JSONDecodeError:
        loaded = [text]
    pieces = [str(p).strip() for p in (loaded if isinstance(loaded, list) else [loaded]) if str(p).strip()]
    return pieces or None


class ProvingSteps(RunnerBase):
    def _sprint(self, cycle: int, pid: str, nid: str, state: SSDState) -> SSDState:
        bp = state.blueprints[pid]
        node = bp.nodes[nid]
        cache = self.cache.get(pid, nid, expected_lean_stmt_sha=node.lean_stmt_sha)
        if cache is None:
            raise RuntimeError(f"{nid} is LEAF_READY without a valid PASS cache entry")
        stmt = full_stmt(bp, nid)
        write_path = prepare_attempt(self.cfg.lean_proj, nid)
        register = build_register_packet(node=replace(node, lean_stmt=stmt), cache=cache,
                                         last_errors=self._last_gate_errors(nid), write_path=write_path)
        before = snapshot(self.cfg.lean_proj)
        raw: str | None = None
        try:
            raw = run_prover(self.caller.bind(cycle=cycle, pid=pid, node=nid), register)
        except (AgentCallError, NoPoolAvailable):
            pass  # the file may still hold a usable attempt; scope check and gate decide
        call_id = self.caller.last_call_id

        offending = out_of_scope_writes(before, write_path)
        if offending:
            rollback(before, offending)
            self._violation(call_id, "lean", ViolationKind.WRITE_OUTSIDE, f"wrote outside {write_path}: {offending}")
            _, state = self.events.append(cycle=cycle, pid=pid, node=nid, event=EventKind.GATE, detail={
                "result": GateResult.VIOLATION.value, "source": "workspace",
                "errors": [f"write outside allowed file: {p}" for p in offending]})
        elif self._attempt_is_empty(write_path):
            pieces = parse_split_request(raw)
            if pieces is not None:
                return self._prover_split_request(cycle, pid, nid, cache, pieces, state)
            state = self._empty_attempt(cycle, pid, nid, state)
        else:
            state = self._gate(cycle, pid, nid, write_path, stmt, state, before=before, call_id=call_id)

        node = state.blueprints[pid].nodes[nid]
        cap = self.cfg.stop.max_lean_attempts
        if node.status != NodeStatus.PROVED and cap is not None and node.attempts >= cap:
            return self._blocked(cycle, pid, nid, f"{node.attempts} gate attempts without PASS", "", state)
        return self._close_upward(cycle, pid, nid, state)

    def _fast_track_sprint(self, cycle: int, pid: str, nid: str, state: SSDState) -> SSDState:
        """One direct Lean attempt for a short deep leaf before spending a Paper session."""
        bp = state.blueprints[pid]
        node = bp.nodes[nid]
        stmt = full_stmt(bp, nid)
        write_path = prepare_attempt(self.cfg.lean_proj, nid)
        register = RegisterPacket(
            node=nid,
            lean_stmt=stmt,
            outline=["Direct Lean attempt (simple leaf fast-track)."],
            refs=[],
            last_errors=self._last_gate_errors(nid),
            write_path=write_path,
        )
        before = snapshot(self.cfg.lean_proj)
        try:
            run_prover(self.caller.bind(cycle=cycle, pid=pid, node=nid), register)
        except (AgentCallError, NoPoolAvailable):
            pass
        call_id = self.caller.last_call_id

        offending = out_of_scope_writes(before, write_path)
        if offending:
            rollback(before, offending)
            self._violation(call_id, "lean", ViolationKind.WRITE_OUTSIDE, f"wrote outside {write_path}: {offending}")
            _, state = self.events.append(cycle=cycle, pid=pid, node=nid, event=EventKind.GATE, detail={
                "result": GateResult.VIOLATION.value, "source": "workspace",
                "errors": [f"write outside allowed file: {p}" for p in offending]})
        elif self._attempt_is_empty(write_path):
            state = self._empty_attempt(cycle, pid, nid, state)
        else:
            state = self._gate(cycle, pid, nid, write_path, stmt, state, before=before, call_id=call_id)

        node = state.blueprints[pid].nodes[nid]
        if node.status == NodeStatus.PROVED:
            return self._close_upward(cycle, pid, nid, state)
        errs = self._last_gate_errors(nid)
        reason = "; ".join(errs) if errs else "fast-track Lean attempt failed"
        return self._fail(cycle, pid, nid, FailureKind.GATE_FAIL, reason, "", state)

    def _attempt_is_empty(self, write_path: str) -> bool:
        path = self.cfg.lean_proj / write_path
        return not path.is_file() or not path.read_text(encoding="utf-8", errors="replace").strip()

    def _empty_attempt(self, cycle: int, pid: str, nid: str, state: SSDState) -> SSDState:
        """Count an empty Attempt.lean as a failed attempt with a plain message, without the gate.

        Gating an empty file "builds successfully" and fails with no message, and that build log
        then reaches the next prover as if it were feedback on a proof.
        """
        _, state = self.events.append(cycle=cycle, pid=pid, node=nid, event=EventKind.GATE, detail={
            "result": GateResult.FAIL.value, "source": "workspace", "errors": [EMPTY_ATTEMPT_ERROR]})
        return state

    def _prover_split_request(self, cycle: int, pid: str, nid: str, cache: CacheEntry,
                              pieces: list[str], state: SSDState) -> SSDState:
        """The prover left the file empty and asked for a split: reopen the node with a GAP
        verdict naming its pieces, so the scheduler splits it instead of re-sprinting it."""
        node = state.blueprints[pid].nodes[nid]
        self.cache.put(pid, CacheEntry(node=nid, lean_stmt_sha=node.lean_stmt_sha, verdict=PaperVerdict.GAP,
                                       outline=list(cache.outline), gaps=pieces, refs=list(cache.refs),
                                       session=f"cycle{cycle}-prover"))
        _, state = self.events.append(cycle=cycle, pid=pid, node=nid, event=EventKind.PAPER_VERDICT, detail={
            "verdict": PaperVerdict.GAP.value, "source": "prover",
            "reason": f"prover requested a split into {len(pieces)} pieces"})
        return state

    def _gate(self, cycle: int, pid: str, nid: str, write_path: str, stmt: str, state: SSDState, *,
              before: Snapshot | None, call_id: str | None) -> SSDState:
        node = state.blueprints[pid].nodes[nid]
        stmt_file = self.cfg.run_dir / "dram" / "expected_stmt.lean"
        stmt_file.parent.mkdir(parents=True, exist_ok=True)
        stmt_file.write_text(stmt, encoding="utf-8")
        # Pin the exact bytes the gate is about to judge. The result stored on PASS must be these
        # bytes; if the file changes while the gate runs (another writer in lean_proj), the
        # verdict no longer describes any file we could store, so it is downgraded to FAIL.
        attempt_file = self.cfg.lean_proj / write_path
        judged = attempt_file.read_bytes()
        if node.root_kind is not None:
            # Roots are judged against the locked Target/Negation.lean, and the target side
            # also runs the locked NonVacuity.lean (verify-leaf skips both).
            side = "target" if node.root_kind == RootKind.TARGET else "negation"
            v = self.gate.verify_root(lean_proj=self.cfg.lean_proj, run_dir=self.cfg.run_dir, pid=pid,
                                      node=nid, side=side, attempt=write_path)
        else:
            v = self.gate.verify_leaf(lean_proj=self.cfg.lean_proj, run_dir=self.cfg.run_dir, pid=pid,
                                      node=nid, stmt_file=stmt_file, attempt=write_path)
        after = attempt_file.read_bytes() if attempt_file.is_file() else b""
        if after != judged:
            v = replace(v, result=GateResult.FAIL, errors=[
                *v.errors,
                (f"attempt changed while the gate ran (judged sha {sha256_bytes(judged)[:12]}, "
                 f"now {sha256_bytes(after)[:12]}); verdict {v.result.value} discarded")])
        log_path, _ = self.archive.write_gate_log(nid, node.attempts + 1, v.raw_log)
        if v.result == GateResult.VIOLATION:
            if before is not None:
                rollback(before, [write_path])
            kind = ViolationKind.SORRY_SMUGGLE if "sorry" in str(v.violations) else ViolationKind.AXIOM
            self._violation(call_id, "lean" if call_id else "runner.assembly", kind,
                            "; ".join(v.violations) or "gate violation")
        detail: dict[str, Any] = {
            "result": v.result.value, "source": "gate" if before is not None else "assembly",
            "checks": v.checks, "errors": v.errors, "violations": v.violations,
            "gate_sha": v.gate_sha, "lean_version": v.lean_version, "log": log_path,
        }
        if v.result == GateResult.PASS:
            result = self._result_path(pid, nid)
            result.parent.mkdir(parents=True, exist_ok=True)
            result.write_bytes(judged)
            detail["result_sha"] = sha256_bytes(judged)
        _, state = self.events.append(cycle=cycle, pid=pid, node=nid, event=EventKind.GATE, detail=detail)
        if v.result != GateResult.PASS and before is None:
            state = self._fail(cycle, pid, nid, FailureKind.GATE_FAIL,
                               "assembled parent proof rejected by gate", log_path, state)
        return state

    def _close_upward(self, cycle: int, pid: str, nid: str, state: SSDState) -> SSDState:
        """While a PROVED node completes its parent's split, assemble the parent and gate it."""
        while True:
            bp = state.blueprints[pid]
            node = bp.nodes[nid]
            if node.status != NodeStatus.PROVED or node.parent is None:
                return state
            parent = bp.nodes[node.parent]
            if parent.status != NodeStatus.SPLIT or not all(
                    bp.nodes[c].status == NodeStatus.PROVED for c in parent.children):
                return state
            proofs = {c: self._result_path(pid, c).read_text(encoding="utf-8") for c in parent.children}
            try:
                source = assemble_parent_proof(bp, parent.id, proofs)
            except AssemblyError as exc:
                _, state = self.events.append(cycle=cycle, pid=pid, node=parent.id, event=EventKind.GATE,
                                              detail={"result": GateResult.FAIL.value, "source": "assembly",
                                                      "errors": [str(exc)]})
                return self._fail(cycle, pid, parent.id, FailureKind.GATE_FAIL, str(exc), "", state)
            write_path = prepare_attempt(self.cfg.lean_proj, parent.id)
            (self.cfg.lean_proj / write_path).write_text(source, encoding="utf-8")
            state = self._gate(cycle, pid, parent.id, write_path, full_stmt(bp, parent.id), state,
                               before=None, call_id=None)
            nid = parent.id

    def _resume_pending_upward(self, cycle: int, state: SSDState) -> SSDState:
        """After a crash between a child's PASS and its parent's assembly, finish the assembly."""
        for pid in self._open_pids(state):
            bp = state.blueprints[pid]
            for node in bp.nodes.values():
                if (node.status == NodeStatus.SPLIT and node.attempts == 0 and node.children
                        and all(bp.nodes[c].status == NodeStatus.PROVED for c in node.children)):
                    state = self._close_upward(cycle, pid, node.children[0], state)
        return state
