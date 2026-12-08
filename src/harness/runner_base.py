"""Runner state and shared helpers. Split from runner.py to keep files small; the class chain is
RunnerBase → ProvingSteps (runner_proving.py) → Runner (runner.py)."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

from harness.agent_call import AgentCaller, utc_now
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
from harness.dag.lean_check import LeanChecker
from harness.gate_client import GateClient
from harness.memory.archive import ArchiveStore
from harness.memory.events import EventStore
from harness.memory.layers import CacheStore, DRAMStore
from harness.memory.ssd import SSDState
from harness.pools.router import Router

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
    k: int = 5
    max_cycles: int = 50
    max_lean_attempts: int | None = None
    max_gap_loops: int | None = None  # rejected splits of one node before it is BLOCKED
    max_split_depth: int | None = None
    max_nodes: int | None = None
    failure_expiry_cycles: int = 20


class RunnerBase:
    def __init__(self, cfg: RunnerConfig, router: Router, gate: GateClient, checker: LeanChecker) -> None:
        if cfg.lean_proj.resolve().is_relative_to(cfg.run_dir.resolve()):
            raise ValueError("lean_proj must live outside run_dir (the Lean agent's cwd is lean_proj)")
        self.cfg = cfg
        self.gate = gate
        self.checker = checker
        self.events = EventStore(cfg.run_dir)
        self.archive = ArchiveStore(cfg.run_dir)
        self.cache = CacheStore(cfg.run_dir)
        self.dram = DRAMStore(cfg.run_dir)
        self.caller = AgentCaller(run_id=cfg.run_id, harness_sha=cfg.harness_sha, archive=self.archive,
                                  router=router, prompts_dir=cfg.prompts_dir, lean_proj=cfg.lean_proj)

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
                            expires_after_cycles=self.cfg.failure_expiry_cycles)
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
