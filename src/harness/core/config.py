"""Run configuration and stop-condition loading/validation (§2, §8)."""

from __future__ import annotations

import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from harness.core.hashing import canonical_sha256
from harness.core.schemas import (
    SchemaViolationError,
    _check_keys,
    _optional_int,
    _optional_str,
    _require_dict,
    _require_int,
    _require_str,
)


@dataclass(frozen=True)
class StopConditions:
    """Configurable stop conditions (§8). Individual caps may remain None while TBD."""

    k_max_outline_steps: int = 5
    max_lean_attempts: int | None = None
    max_gap_loops: int | None = None
    max_split_depth: int | None = None
    max_nodes: int | None = None
    max_problem_budget_tokens: int | None = None
    max_no_progress_cycles: int | None = None
    max_total_budget_tokens: int | None = None
    max_wall_clock_seconds: int | None = None
    failure_default_expires_after_cycles: int = 20

    def to_dict(self) -> dict[str, Any]:
        return {
            "k_max_outline_steps": self.k_max_outline_steps,
            "node": {
                "max_lean_attempts": self.max_lean_attempts,
                "max_gap_loops": self.max_gap_loops,
            },
            "problem": {
                "max_split_depth": self.max_split_depth,
                "max_nodes": self.max_nodes,
                "max_budget_tokens": self.max_problem_budget_tokens,
                "max_no_progress_cycles": self.max_no_progress_cycles,
            },
            "run": {
                "max_total_budget_tokens": self.max_total_budget_tokens,
                "max_wall_clock_seconds": self.max_wall_clock_seconds,
            },
            "failure_default_expires_after_cycles": self.failure_default_expires_after_cycles,
        }

    @classmethod
    def from_dict(cls, data: Any) -> StopConditions:
        d = _require_dict(data, "StopConditions")
        _check_keys(
            d,
            {"k_max_outline_steps", "node", "problem", "run", "failure_default_expires_after_cycles"},
            {"_note"},
            ctx="StopConditions",
        )
        node = _require_dict(d["node"], "StopConditions.node")
        _check_keys(node, {"max_lean_attempts", "max_gap_loops"}, ctx="StopConditions.node")
        prob = _require_dict(d["problem"], "StopConditions.problem")
        _check_keys(
            prob,
            {"max_split_depth", "max_nodes", "max_budget_tokens", "max_no_progress_cycles"},
            ctx="StopConditions.problem",
        )
        run = _require_dict(d["run"], "StopConditions.run")
        _check_keys(
            run,
            {"max_total_budget_tokens", "max_wall_clock_seconds"},
            ctx="StopConditions.run",
        )
        return cls(
            k_max_outline_steps=_require_int(d["k_max_outline_steps"], "k_max_outline_steps", minimum=1),
            max_lean_attempts=_optional_int(node["max_lean_attempts"], "node.max_lean_attempts", minimum=1),
            max_gap_loops=_optional_int(node["max_gap_loops"], "node.max_gap_loops", minimum=1),
            max_split_depth=_optional_int(prob["max_split_depth"], "problem.max_split_depth", minimum=1),
            max_nodes=_optional_int(prob["max_nodes"], "problem.max_nodes", minimum=1),
            max_problem_budget_tokens=_optional_int(
                prob["max_budget_tokens"], "problem.max_budget_tokens", minimum=1
            ),
            max_no_progress_cycles=_optional_int(
                prob["max_no_progress_cycles"], "problem.max_no_progress_cycles", minimum=1
            ),
            max_total_budget_tokens=_optional_int(
                run["max_total_budget_tokens"], "run.max_total_budget_tokens", minimum=1
            ),
            max_wall_clock_seconds=_optional_int(
                run["max_wall_clock_seconds"], "run.max_wall_clock_seconds", minimum=1
            ),
            failure_default_expires_after_cycles=_require_int(
                d["failure_default_expires_after_cycles"],
                "failure_default_expires_after_cycles",
                minimum=1,
            ),
        )

    @classmethod
    def load(cls, path: Path) -> StopConditions:
        return cls.from_dict(json.loads(path.read_text(encoding="utf-8")))


@dataclass(frozen=True)
class ProblemLockSpec:
    """SHA-256 hashes of human-locked problem inputs (§2, §5.6)."""

    pid: str
    target_sha: str
    negation_sha: str | None
    non_vacuity_sha: str
    informal_sha: str
    lit_brief_sha: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "pid": self.pid,
            "target_sha": self.target_sha,
            "negation_sha": self.negation_sha,
            "non_vacuity_sha": self.non_vacuity_sha,
            "informal_sha": self.informal_sha,
            "lit_brief_sha": self.lit_brief_sha,
        }

    @classmethod
    def from_dict(cls, data: Any) -> ProblemLockSpec:
        d = _require_dict(data, "ProblemLockSpec")
        _check_keys(
            d,
            {"pid", "target_sha", "negation_sha", "non_vacuity_sha", "informal_sha", "lit_brief_sha"},
            ctx="ProblemLockSpec",
        )
        return cls(
            pid=_require_str(d["pid"], "pid", non_empty=True),
            target_sha=_require_str(d["target_sha"], "target_sha", non_empty=True),
            negation_sha=_optional_str(d["negation_sha"], "negation_sha", non_empty=True),
            non_vacuity_sha=_require_str(d["non_vacuity_sha"], "non_vacuity_sha", non_empty=True),
            informal_sha=_require_str(d["informal_sha"], "informal_sha", non_empty=True),
            lit_brief_sha=_require_str(d["lit_brief_sha"], "lit_brief_sha", non_empty=True),
        )


@dataclass(frozen=True)
class RunConfig:
    """Immutable run-level configuration frozen before a run starts."""

    run_id: str
    harness_sha: str
    gate_sha: str
    problems: list[ProblemLockSpec]
    stop_conditions: StopConditions
    auto_push_remote: str | None
    auto_push_branch: str | None
    created_at: str

    def config_sha(self) -> str:
        return canonical_sha256(self.to_dict())

    def to_dict(self) -> dict[str, Any]:
        return {
            "run_id": self.run_id,
            "harness_sha": self.harness_sha,
            "gate_sha": self.gate_sha,
            "problems": [p.to_dict() for p in self.problems],
            "stop_conditions": self.stop_conditions.to_dict(),
            "auto_push_remote": self.auto_push_remote,
            "auto_push_branch": self.auto_push_branch,
            "created_at": self.created_at,
        }

    @classmethod
    def from_dict(cls, data: Any) -> RunConfig:
        d = _require_dict(data, "RunConfig")
        _check_keys(
            d,
            {
                "run_id",
                "harness_sha",
                "gate_sha",
                "problems",
                "stop_conditions",
                "auto_push_remote",
                "auto_push_branch",
                "created_at",
            },
            ctx="RunConfig",
        )
        if not isinstance(d["problems"], list) or len(d["problems"]) == 0:
            raise SchemaViolationError("problems must be a non-empty list", "problems")
        problems = [ProblemLockSpec.from_dict(p) for p in d["problems"]]
        pids = [p.pid for p in problems]
        if len(pids) != len(set(pids)):
            raise SchemaViolationError(f"duplicate problem ids: {pids}", "problems")
        return cls(
            run_id=_require_str(d["run_id"], "run_id", non_empty=True),
            harness_sha=_require_str(d["harness_sha"], "harness_sha", non_empty=True),
            gate_sha=_require_str(d["gate_sha"], "gate_sha", non_empty=True),
            problems=problems,
            stop_conditions=StopConditions.from_dict(d["stop_conditions"]),
            auto_push_remote=_optional_str(d["auto_push_remote"], "auto_push_remote", non_empty=True),
            auto_push_branch=_optional_str(d["auto_push_branch"], "auto_push_branch", non_empty=True),
            created_at=_require_str(d["created_at"], "created_at", non_empty=True),
        )

    def save(self, path: Path) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(self.to_dict(), indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    @classmethod
    def load(cls, path: Path) -> RunConfig:
        return cls.from_dict(json.loads(path.read_text(encoding="utf-8")))
