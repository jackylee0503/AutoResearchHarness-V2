"""Runner state and shared helpers. Split from runner.py to keep files small; the class chain is
RunnerBase → ProvingSteps (runner_proving.py) → Runner (runner.py)."""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import UTC, datetime
from pathlib import Path

from harness.agent_call import AgentCaller, utc_now
from harness.core.config import StopConditions
from harness.core.hashing import sha256_file
from harness.core.schemas import (
    EventKind,
    FailureKind,
    FailureRecord,
    NodeStatus,
    ProblemOutcome,
    ViolationKind,
    ViolationRecord,
)
from harness.dag.assembly import live_nodes
from harness.dag.lean_check import LeanChecker
from harness.gate_client import GateClient
from harness.memory.archive import ArchiveStore
from harness.memory.events import EventStore
from harness.memory.layers import CacheStore, DRAMStore
from harness.memory.ssd import SSDState
from harness.pools.router import Router
from harness.stop import RUN, evaluate
from harness.workspace_git import RunCommitter

FRONTIER = (NodeStatus.OPEN, NodeStatus.LEAF_READY)


class TreeInvariantError(RuntimeError):
    """The live tree no longer assembles to the locked root (§5.6 principle 2). Run aborts."""


@dataclass(frozen=True)
class RunnerConfig:
    run_id: str
    run_dir: Path
    lean_proj: Path
    prompts_dir: Path
    harness_sha: str
    stop: StopConditions = field(default_factory=StopConditions)
    max_cycles: int = 50  # safety net; the §8 conditions in `stop` are the real limits
    call_timeout_s: float = 3600.0  # per agent call (v1: 30 min)
    pool_wait_max_s: float = 0.0  # per call: how long to wait for a cooling pool (0 = don't)


class RunnerBase:
    def __init__(
        self,
        cfg: RunnerConfig,
        router: Router,
        gate: GateClient,
        checker: LeanChecker,
        *,
        committer: RunCommitter | None = None,
    ) -> None:
        if cfg.lean_proj.resolve().is_relative_to(cfg.run_dir.resolve()):
            raise ValueError("lean_proj must live outside run_dir (the Lean agent's cwd is lean_proj)")
        self.cfg = cfg
        self.gate = gate
        self.checker = checker
        self.committer = committer
        self.events = EventStore(cfg.run_dir)
        self.archive = ArchiveStore(cfg.run_dir)
        self.cache = CacheStore(cfg.run_dir)
        self.dram = DRAMStore(cfg.run_dir)
        self.caller = AgentCaller(run_id=cfg.run_id, harness_sha=cfg.harness_sha, archive=self.archive,
                                  router=router, prompts_dir=cfg.prompts_dir, lean_proj=cfg.lean_proj,
                                  timeout_s=cfg.call_timeout_s,
                                  pool_wait_max_s=cfg.pool_wait_max_s)

    @staticmethod
    def _open_pids(state: SSDState) -> list[str]:
        return sorted(pid for pid, bp in state.blueprints.items() if bp.outcome == ProblemOutcome.IN_PROGRESS)

    def _locked_shas(self, pid: str) -> dict[str, str]:
        pdir = self.cfg.run_dir / "problems" / pid
        shas = {f"{pid}.root": sha256_file(pdir / "Target.lean")}
        if (pdir / "Negation.lean").is_file():
            shas[f"{pid}.neg"] = sha256_file(pdir / "Negation.lean")
        return shas

    def _result_path(self, pid: str, nid: str) -> Path:
        return self.cfg.run_dir / "ssd" / "results" / pid / f"{nid}.lean"

    def _count_events(self, nid: str, kind: EventKind, **match: str) -> int:
        records, _ = self.events.replay()
        return sum(1 for r in records if r.event == kind and r.node == nid
                   and all(r.detail.get(k) == v for k, v in match.items()))

    def _last_gate_errors(self, nid: str) -> list[str]:
        records, _ = self.events.replay()
        errors: list[str] = []
        for rec in records:
            if rec.event == EventKind.GATE and rec.node == nid:
                errors.extend(str(e) for e in rec.detail.get("errors", []))
        return errors[-3:]

    def _set_status(self, cycle: int, pid: str, nid: str, to: NodeStatus, state: SSDState) -> SSDState:
        node = state.blueprints[pid].nodes[nid]
        _, state = self.events.append(cycle=cycle, pid=pid, node=nid, event=EventKind.STATE_CHANGE,
                                      detail={"from": node.status.value, "to": to.value})
        return state

    def _fail(self, cycle: int, pid: str, nid: str, kind: FailureKind, reason: str, evidence: str,
              state: SSDState) -> SSDState:
        rec = FailureRecord(pid=pid, node=nid, kind=kind, claim=state.blueprints[pid].nodes[nid].lean_stmt,
                            reason=reason or kind.value, evidence=evidence, cycle=cycle,
                            expires_after_cycles=self.cfg.stop.failure_default_expires_after_cycles)
        _, state = self.events.append(cycle=cycle, pid=pid, node=nid, event=EventKind.FAILURE_RECORDED,
                                      detail={"failure": rec.to_dict()})
        return state

    def _violation(self, call_id: str | None, role: str, kind: ViolationKind, detail: str) -> None:
        self.archive.append_violation(ViolationRecord(ts=utc_now(), call_id=call_id, role=role,
                                                      kind=kind, detail=detail))

    def _blocked(self, cycle: int, pid: str, nid: str, reason: str, evidence: str,
                 state: SSDState) -> SSDState:
        state = self._set_status(cycle, pid, nid, NodeStatus.BLOCKED, state)
        return self._fail(cycle, pid, nid, FailureKind.BLOCKED, reason, evidence, state)

    def _check_stop(self, cycle: int, state: SSDState) -> tuple[SSDState, bool]:
        """§8 write-back stop check. Returns (state, whether the whole run is over)."""
        records, _ = self.events.replay()
        decisions = evaluate(state=state, records=records, calls=self.archive.read_call_logs(),
                             stop=self.cfg.stop, open_pids=self._open_pids(state),
                             now=datetime.now(UTC))
        run_reasons = [d.reason for d in decisions if d.scope == RUN]
        for d in decisions:
            if d.scope != RUN and d.scope in self._open_pids(state):
                state = self._close(cycle, d.scope, state, d.reason)
        if run_reasons:
            for pid in self._open_pids(state):
                state = self._close(cycle, pid, state, "; ".join(run_reasons))
        return state, bool(run_reasons)

    def _close_stuck(self, cycle: int, state: SSDState) -> SSDState:
        for pid in self._open_pids(state):
            if not any(n.status in FRONTIER for n in state.blueprints[pid].nodes.values()):
                state = self._close(cycle, pid, state, "no frontier node left")
        return state

    def _close(self, cycle: int, pid: str, state: SSDState, reason: str) -> SSDState:
        bp = state.blueprints[pid]
        partial = any(bp.nodes[n].status == NodeStatus.PROVED and bp.nodes[n].parent is not None
                      for n in live_nodes(bp))
        outcome = ProblemOutcome.PARTIAL if partial else ProblemOutcome.FAILED
        _, state = self.events.append(cycle=cycle, pid=pid, node=None, event=EventKind.STOP_CHECK,
                                      detail={"reason": reason, "outcome": outcome.value})
        return state
