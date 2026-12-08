"""① Runner: the only writer. One cycle = one problem × one node (design §4).

Cycle:  LEAF_READY exists → ④ sprint directly (skip ②③)
        otherwise        → ② scheduler → ③ paper → (PASS) ④ sprint in the same cycle
State lives in logs/events.jsonl; everything else is a projection or an archive. A restarted
runner replays the events and continues at the next cycle.

Not yet here (next steps): SPLIT + assembly check (dag/assembly.py), stop.py conditions beyond
max cycles / lean attempts, commit/push, gate sha/dirty checks.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

from harness.agent_call import AgentCaller, utc_now
from harness.core.hashing import sha256_text
from harness.core.schemas import (
    BlueprintNode,
    CacheEntry,
    EventKind,
    FailureKind,
    FailureRecord,
    NodeStatus,
    PaperVerdict,
    ProblemOutcome,
    RootKind,
    SchedulerAction,
    TaskPacket,
    ViolationKind,
    ViolationRecord,
)
from harness.dag.workspace import (
    out_of_scope_writes,
    prepare_attempt,
    rollback,
    snapshot,
)
from harness.gate_client import GateClient, GateResult
from harness.memory.archive import ArchiveStore
from harness.memory.events import EventStore
from harness.memory.layers import CacheStore, DRAMStore, build_register_packet
from harness.memory.ssd import SSDState, build_scheduler_view
from harness.pools.router import Router
from harness.roles import AgentCallError, run_paper_session, run_prover, run_scheduler

FRONTIER = (NodeStatus.OPEN, NodeStatus.LEAF_READY)


@dataclass(frozen=True)
class RunnerConfig:
    run_id: str
    run_dir: Path
    lean_proj: Path
    prompts_dir: Path
    harness_sha: str
    k: int = 5
    max_cycles: int = 50
    max_lean_attempts: int | None = None
    failure_expiry_cycles: int = 20


class Runner:
    def __init__(self, cfg: RunnerConfig, router: Router, gate: GateClient) -> None:
        if cfg.lean_proj.resolve().is_relative_to(cfg.run_dir.resolve()):
            raise ValueError("lean_proj must live outside run_dir (the Lean agent's cwd is lean_proj)")
        self.cfg = cfg
        self.gate = gate
        self.events = EventStore(cfg.run_dir)
        self.archive = ArchiveStore(cfg.run_dir)
        self.cache = CacheStore(cfg.run_dir)
        self.dram = DRAMStore(cfg.run_dir)
        self.caller = AgentCaller(run_id=cfg.run_id, harness_sha=cfg.harness_sha, archive=self.archive,
                                  router=router, prompts_dir=cfg.prompts_dir, lean_proj=cfg.lean_proj)

    # ---- loop ---------------------------------------------------------------
    def run(self) -> dict[str, ProblemOutcome]:
        records, state = self.events.replay(verify_disk_ssd=True)
        if not records:
            state = self._init_problems()
        cycle = (max(r.cycle for r in records) + 1) if records else 1
        while cycle <= self.cfg.max_cycles:
            state = self._close_stuck(cycle, state)
            if not self._open_pids(state):
                break
            state = self.run_cycle(cycle, state)
            cycle += 1
        for pid in self._open_pids(state):
            state = self._close(cycle, pid, state, "max_cycles reached")
        return {pid: bp.outcome for pid, bp in state.blueprints.items()}

    def run_cycle(self, cycle: int, state: SSDState) -> SSDState:
        for pid in self._open_pids(state):
            for nid, node in sorted(state.blueprints[pid].nodes.items()):
                if node.status == NodeStatus.LEAF_READY:
                    return self._sprint(cycle, pid, nid, state)
        return self._schedule_and_paper(cycle, state)

    # ---- ② + ③ --------------------------------------------------------------
    def _schedule_and_paper(self, cycle: int, state: SSDState) -> SSDState:
        open_pids = set(self._open_pids(state))
        cache = {nid: e for pid in open_pids
                 for nid, e in self.cache.load_all_valid(pid, state.blueprints[pid].nodes).items()}
        view = build_scheduler_view(state, current_cycle=cycle, cache_by_node=cache)
        view["problems"] = [p for p in view["problems"] if p["pid"] in open_pids]
        try:
            choice = run_scheduler(self.caller.bind(cycle=cycle, pid="*", node="*"), view)
        except AgentCallError:
            return state  # logged by the caller; the cycle is spent
        if choice.action == SchedulerAction.SPLIT:
            raise NotImplementedError("SPLIT lands with dag/assembly.py (assembly check)")

        pid, bp = choice.pid, state.blueprints[choice.pid]
        node = bp.nodes[choice.node]
        parent = bp.nodes.get(node.parent) if node.parent else None
        packet = TaskPacket(
            cycle=cycle, pid=pid, node=node.id, action=SchedulerAction.PAPER,
            informal=node.informal, lean_stmt=node.lean_stmt,
            parent_informal=parent.informal if parent else None,
            failures=[f for f in state.failures.get(pid, []) if f.node == node.id and f.is_active(cycle)],
            k=self.cfg.k,
        )
        self.dram.write(packet)
        try:
            verdict = run_paper_session(self.caller.bind(cycle=cycle, pid=pid, node=node.id), packet)
        except AgentCallError:
            return state
        finally:
            self.dram.clear()

        self.cache.put(pid, CacheEntry(node=node.id, lean_stmt_sha=node.lean_stmt_sha,
                                       verdict=verdict.verdict, outline=verdict.outline,
                                       gaps=verdict.gaps, refs=verdict.refs, session=f"cycle{cycle}"))
        _, state = self.events.append(cycle=cycle, pid=pid, node=node.id, event=EventKind.PAPER_VERDICT,
                                      detail={"verdict": verdict.verdict.value, "reason": verdict.reason})
        if verdict.verdict == PaperVerdict.FALSE:
            state = self._fail(cycle, pid, node.id, FailureKind.FALSE, verdict.reason or "", "", state)
        if verdict.verdict == PaperVerdict.PASS:
            state = self._sprint(cycle, pid, node.id, state)
        return state

    # ---- ④ ------------------------------------------------------------------
    def _sprint(self, cycle: int, pid: str, nid: str, state: SSDState) -> SSDState:
        node = state.blueprints[pid].nodes[nid]
        cache = self.cache.get(pid, nid, expected_lean_stmt_sha=node.lean_stmt_sha)
        if cache is None:
            raise RuntimeError(f"{nid} is LEAF_READY without a valid PASS cache entry")
        write_path = prepare_attempt(self.cfg.lean_proj, nid)
        register = build_register_packet(node=node, cache=cache, last_errors=self._last_gate_errors(nid),
                                         write_path=write_path)
        before = snapshot(self.cfg.lean_proj)
        try:
            run_prover(self.caller.bind(cycle=cycle, pid=pid, node=nid), register)
        except AgentCallError:
            pass  # the file may still hold a usable attempt; scope check and gate decide
        call_id = self.caller.last_call_id

        offending = out_of_scope_writes(before, write_path)
        if offending:
            rollback(before, offending)
            self._violation(call_id, ViolationKind.WRITE_OUTSIDE, f"wrote outside {write_path}: {offending}")
            detail = {"result": GateResult.VIOLATION.value, "source": "workspace",
                      "errors": [f"write outside allowed file: {p}" for p in offending]}
        else:
            stmt_file = self.cfg.run_dir / "dram" / "expected_stmt.lean"
            stmt_file.parent.mkdir(parents=True, exist_ok=True)
            stmt_file.write_text(node.lean_stmt, encoding="utf-8")
            v = self.gate.verify_leaf(lean_proj=self.cfg.lean_proj, run_dir=self.cfg.run_dir, pid=pid,
                                      node=nid, stmt_file=stmt_file, attempt=write_path)
            log_path, _ = self.archive.write_gate_log(nid, node.attempts + 1, v.raw_log)
            if v.result == GateResult.VIOLATION:
                rollback(before, [write_path])
                self._violation(call_id, ViolationKind.SORRY_SMUGGLE if "sorry" in str(v.violations)
                                else ViolationKind.AXIOM, "; ".join(v.violations) or "gate violation")
            if v.result == GateResult.PASS:
                result_file = self.cfg.run_dir / "ssd" / "results" / pid / f"{nid}.lean"
                result_file.parent.mkdir(parents=True, exist_ok=True)
                result_file.write_bytes((self.cfg.lean_proj / write_path).read_bytes())
            detail = {"result": v.result.value, "source": "gate", "checks": v.checks, "errors": v.errors,
                      "violations": v.violations, "gate_sha": v.gate_sha,
                      "lean_version": v.lean_version, "log": log_path}
        _, state = self.events.append(cycle=cycle, pid=pid, node=nid, event=EventKind.GATE, detail=detail)

        node = state.blueprints[pid].nodes[nid]
        cap = self.cfg.max_lean_attempts
        if node.status != NodeStatus.PROVED and cap is not None and node.attempts >= cap:
            _, state = self.events.append(cycle=cycle, pid=pid, node=nid, event=EventKind.STATE_CHANGE,
                                          detail={"from": node.status.value, "to": NodeStatus.BLOCKED.value})
            state = self._fail(cycle, pid, nid, FailureKind.BLOCKED,
                               f"{node.attempts} gate attempts without PASS", detail.get("log", ""), state)
        return state

    # ---- helpers ------------------------------------------------------------
    def _init_problems(self) -> SSDState:
        state = SSDState()
        problems_dir = self.cfg.run_dir / "problems"
        for pdir in sorted(p for p in problems_dir.iterdir() if p.is_dir()):
            pid = pdir.name
            informal = (pdir / "informal.md").read_text(encoding="utf-8") if (pdir / "informal.md").is_file() else ""
            roots = {"target_root": self._root(pid, "root", pdir / "Target.lean", informal, RootKind.TARGET),
                     "negation_root": None}
            if (pdir / "Negation.lean").is_file():
                roots["negation_root"] = self._root(pid, "neg", pdir / "Negation.lean", "", RootKind.NEGATION)
            _, state = self.events.append(cycle=0, pid=pid, node=None, event=EventKind.PROBLEM_INIT, detail=roots)
        return state

    @staticmethod
    def _root(pid: str, suffix: str, path: Path, informal: str, kind: RootKind) -> dict:
        stmt = path.read_text(encoding="utf-8")
        return BlueprintNode(id=f"{pid}.{suffix}", parent=None, children=[], status=NodeStatus.OPEN,
                             informal=informal, lean_stmt=stmt, lean_stmt_sha=sha256_text(stmt),
                             split_check=None, depth=0, visits=0, attempts=0, created_cycle=0,
                             root_kind=kind).to_dict()

    @staticmethod
    def _open_pids(state: SSDState) -> list[str]:
        return sorted(pid for pid, bp in state.blueprints.items() if bp.outcome == ProblemOutcome.IN_PROGRESS)

    def _close_stuck(self, cycle: int, state: SSDState) -> SSDState:
        for pid in self._open_pids(state):
            if not any(n.status in FRONTIER for n in state.blueprints[pid].nodes.values()):
                state = self._close(cycle, pid, state, "no frontier node left")
        return state

    def _close(self, cycle: int, pid: str, state: SSDState, reason: str) -> SSDState:
        bp = state.blueprints[pid]
        partial = any(n.status == NodeStatus.PROVED and n.parent is not None for n in bp.nodes.values())
        outcome = ProblemOutcome.PARTIAL if partial else ProblemOutcome.FAILED
        _, state = self.events.append(cycle=cycle, pid=pid, node=None, event=EventKind.STOP_CHECK,
                                      detail={"reason": reason, "outcome": outcome.value})
        return state

    def _last_gate_errors(self, nid: str) -> list[str]:
        records, _ = self.events.replay()
        errors: list[str] = []
        for rec in records:
            if rec.event == EventKind.GATE and rec.node == nid:
                errors.extend(str(e) for e in rec.detail.get("errors", []))
        return errors[-3:]

    def _fail(self, cycle: int, pid: str, nid: str, kind: FailureKind, reason: str, evidence: str,
              state: SSDState) -> SSDState:
        rec = FailureRecord(pid=pid, node=nid, kind=kind, claim=state.blueprints[pid].nodes[nid].lean_stmt,
                            reason=reason or kind.value, evidence=evidence, cycle=cycle,
                            expires_after_cycles=self.cfg.failure_expiry_cycles)
        _, state = self.events.append(cycle=cycle, pid=pid, node=nid, event=EventKind.FAILURE_RECORDED,
                                      detail={"failure": rec.to_dict()})
        return state

    def _violation(self, call_id: str | None, kind: ViolationKind, detail: str) -> None:
        self.archive.append_violation(ViolationRecord(ts=utc_now(), call_id=call_id, role="lean",
                                                      kind=kind, detail=detail))
