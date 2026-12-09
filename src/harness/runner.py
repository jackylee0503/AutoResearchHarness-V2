"""① Runner: the only writer. One cycle = one problem × one node (design §4).

Cycle:  LEAF_READY exists → ④ sprint directly (skip ②③)
        otherwise        → ② scheduler → PAPER: ③ paper → (PASS) ④ sprint in the same cycle
                                       → SPLIT: split check + whole-tree assembly check
State lives in logs/events.jsonl; everything else is a projection or an archive. A restarted
runner replays the events, re-verifies the tree against the locked roots, and continues.

Not yet here: commit/push, gate sha/dirty checks.
"""

from __future__ import annotations

import json
from pathlib import Path

from harness.core.hashing import sha256_text
from harness.core.schemas import (
    BlueprintNode,
    CacheEntry,
    EventKind,
    EventRecord,
    FailureKind,
    NodeStatus,
    PaperVerdict,
    ProblemOutcome,
    RootKind,
    SchedulerAction,
    SchedulerOutput,
    TaskPacket,
    ViolationKind,
)
from harness.dag.assembly import (
    SplitRejected,
    check_split,
    child_nodes,
    full_stmt,
    root_of,
    verify_tree,
)
from harness.dag.lean_context import extract_lean_context
from harness.memory.ssd import (
    SSDState,
    apply_event,
    build_scheduler_view,
    ssd_state_hash,
)
from harness.pools.router import NoPoolAvailable
from harness.roles import AgentCallError, run_paper_session, run_scheduler
from harness.runner_base import RunnerConfig, TreeInvariantError
from harness.runner_proving import ProvingSteps

__all__ = ["Runner", "RunnerConfig", "TreeInvariantError"]


class Runner(ProvingSteps):
    # ---- loop ---------------------------------------------------------------
    def run(self) -> dict[str, ProblemOutcome]:
        records, state = self.events.replay(verify_disk_ssd=True)
        if not records:
            state = self._init_problems()
        cycle = (max(r.cycle for r in records) + 1) if records else 1
        self._assert_tree(state, with_lean=True)
        state = self._resume_pending_upward(cycle, state)
        last_cycle = cycle - 1
        consecutive_noop = 0
        while cycle <= self.cfg.max_cycles:
            state = self._close_stuck(cycle, state)
            if not self._open_pids(state):
                break
            prev_hash = ssd_state_hash(state)
            state = self.run_cycle(cycle, state)
            self._assert_tree(state, with_lean=False)
            state, run_over = self._check_stop(cycle, state)
            state = self._commit_cycle(cycle, state)
            last_cycle = cycle
            if ssd_state_hash(state) == prev_hash:
                consecutive_noop += 1
            else:
                consecutive_noop = 0
            if run_over or consecutive_noop >= 10:
                break
            cycle += 1
        for pid in self._open_pids(state):
            state = self._close(cycle, pid, state, "max_cycles reached")
            last_cycle = cycle
        self._write_final_state(state)
        if self.committer is not None:
            self.committer.commit_cycle(last_cycle)
        return {pid: bp.outcome for pid, bp in state.blueprints.items()}

    def _commit_cycle(self, cycle: int, state: SSDState) -> SSDState:
        if self.committer is None:
            return state
        info = self.committer.commit_cycle(cycle)
        if info is None:
            return state
        _, state = self.events.append(
            cycle=cycle,
            pid="*",
            node=None,
            event=EventKind.COMMIT,
            detail={"sha": info.sha, "pushed": info.pushed, "error": info.error},
        )
        return state

    def _write_final_state(self, state: SSDState) -> None:
        records, _ = self.events.replay(verify_disk_ssd=False)
        payload = {
            "ssd_hash": ssd_state_hash(state),
            "outcomes": {pid: bp.outcome.value for pid, bp in sorted(state.blueprints.items())},
            "events": len(records),
            "last_event_hash": records[-1].event_hash if records else None,
        }
        out = self.cfg.run_dir / "final_state.json"
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8")

    def run_cycle(self, cycle: int, state: SSDState) -> SSDState:
        self.caller.router.begin_cycle()
        for pid in self._open_pids(state):
            for nid, node in sorted(state.blueprints[pid].nodes.items()):
                if node.status == NodeStatus.LEAF_READY:
                    return self._sprint(cycle, pid, nid, state)
        return self._schedule(cycle, state)

    def _assert_tree(self, state: SSDState, *, with_lean: bool) -> None:
        for pid in self._open_pids(state):
            problems = verify_tree(state.blueprints[pid], self.checker if with_lean else None,
                                   locked_shas=self._locked_shas(pid))
            if problems:
                self._violation(None, "runner", ViolationKind.SHA_MISMATCH, f"{pid}: {'; '.join(problems)}")
                raise TreeInvariantError(f"{pid}: {'; '.join(problems)}")

    # ---- ② ------------------------------------------------------------------
    def _schedule(self, cycle: int, state: SSDState) -> SSDState:
        open_pids = set(self._open_pids(state))
        cache = {nid: e for pid in open_pids
                 for nid, e in self.cache.load_all_valid(pid, state.blueprints[pid].nodes).items()}
        view = build_scheduler_view(state, current_cycle=cycle, cache_by_node=cache)
        view["problems"] = [p for p in view["problems"] if p["pid"] in open_pids]
        try:
            choice = run_scheduler(self.caller.bind(cycle=cycle, pid="*", node="*"), view)
        except (AgentCallError, NoPoolAvailable):
            return state  # logged by the caller; the cycle is spent
        if choice.action == SchedulerAction.SPLIT:
            return self._split(cycle, choice, state)
        return self._paper(cycle, choice.pid, choice.node, state)

    # ---- ③ ------------------------------------------------------------------
    @staticmethod
    def _is_simple_leaf(node: BlueprintNode) -> bool:
        return (
            node.parent is not None
            and node.depth >= 3
            and node.attempts == 0
            and len(node.lean_stmt.splitlines()) <= 8
            and len(node.lean_stmt) <= 600
        )

    def _paper(self, cycle: int, pid: str, nid: str, state: SSDState) -> SSDState:
        bp = state.blueprints[pid]
        node = bp.nodes[nid]
        if self._is_simple_leaf(node) and self.cache.get(pid, nid, expected_lean_stmt_sha=node.lean_stmt_sha) is None:
            return self._fast_track_sprint(cycle, pid, nid, state)

        parent = bp.nodes.get(node.parent) if node.parent else None
        stmt = full_stmt(bp, nid)
        lean_context = extract_lean_context(self.cfg.lean_proj, stmt)
        packet = TaskPacket(
            cycle=cycle, pid=pid, node=nid, action=SchedulerAction.PAPER,
            informal=node.informal, lean_stmt=stmt,
            parent_informal=parent.informal if parent else None,
            failures=[f for f in state.failures.get(pid, []) if f.node == nid and f.is_active(cycle)],
            k=self.cfg.stop.k_max_outline_steps,
            lean_context=lean_context,
        )
        self.dram.write(packet)
        checkpoint_path = self.cfg.run_dir / "dram" / "paper_checkpoint.json"
        try:
            verdict = run_paper_session(
                self.caller.bind(cycle=cycle, pid=pid, node=nid),
                packet,
                checkpoint_path=checkpoint_path,
            )
        except (AgentCallError, NoPoolAvailable):
            return state
        finally:
            self.dram.clear()

        self.cache.put(pid, CacheEntry(node=nid, lean_stmt_sha=node.lean_stmt_sha,
                                       verdict=verdict.verdict, outline=verdict.outline,
                                       gaps=verdict.gaps, refs=verdict.refs, session=f"cycle{cycle}"))
        _, state = self.events.append(cycle=cycle, pid=pid, node=nid, event=EventKind.PAPER_VERDICT,
                                      detail={"verdict": verdict.verdict.value, "reason": verdict.reason})
        if verdict.verdict == PaperVerdict.FALSE:
            state = self._fail(cycle, pid, nid, FailureKind.FALSE, verdict.reason or "", "", state)
        if verdict.verdict == PaperVerdict.PASS:
            state = self._sprint(cycle, pid, nid, state)
        return state

    # ---- split --------------------------------------------------------------
    def _split(self, cycle: int, choice: SchedulerOutput, state: SSDState) -> SSDState:
        pid = choice.pid
        bp = state.blueprints[pid]
        parent = bp.nodes[choice.node]
        skeleton = choice.parent_proof_skeleton or ""
        try:
            depth_cap, node_cap = self.cfg.stop.max_split_depth, self.cfg.stop.max_nodes
            if depth_cap is not None and parent.depth + 1 > depth_cap:
                raise SplitRejected(f"split depth {parent.depth + 1} exceeds {depth_cap}")
            if node_cap is not None and len(bp.nodes) + len(choice.children) > node_cap:
                raise SplitRejected(f"node count would exceed {node_cap}")
            check_split(bp, parent.id, skeleton, choice.children)
            n_existing = sum(1 for n in bp.nodes.values() if n.parent is not None)
            ids = [f"{pid}.n{n_existing + i + 1}" for i in range(len(choice.children))]
            kids = child_nodes(parent, choice.children, ids, cycle)
            detail = {"result": "PASS", "skeleton": skeleton, "children": [k.to_dict() for k in kids]}
            preview = apply_event(state, EventRecord(
                seq=0, ts="preview", cycle=cycle, pid=pid, node=parent.id, event=EventKind.SPLIT_CHECK,
                detail=detail, prev_hash="preview", ssd_hash="preview", event_hash="preview"))
            problems = verify_tree(preview.blueprints[pid], self.checker, locked_shas=self._locked_shas(pid),
                                   root_ids=[root_of(bp, parent.id).id])
            if problems:
                raise SplitRejected("assembly check failed: " + "; ".join(problems))
        except SplitRejected as exc:
            _, state = self.events.append(cycle=cycle, pid=pid, node=parent.id, event=EventKind.SPLIT_CHECK,
                                          detail={"result": "FAIL", "reason": str(exc)})
            state = self._fail(cycle, pid, parent.id, FailureKind.SPLIT_REJECTED, str(exc), "", state)
            cap = self.cfg.stop.max_gap_loops
            if cap is not None and self._count_events(parent.id, EventKind.SPLIT_CHECK, result="FAIL") >= cap:
                state = self._blocked(cycle, pid, parent.id, f"{cap} rejected splits", "", state)
            return state
        _, state = self.events.append(cycle=cycle, pid=pid, node=parent.id, event=EventKind.SPLIT_CHECK,
                                      detail=detail)
        self.cache.invalidate(pid, parent.id)
        return state

    # ---- problems -----------------------------------------------------------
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
