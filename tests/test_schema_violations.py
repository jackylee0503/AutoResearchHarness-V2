"""Tests for strict JSON schema validation and violation logging (§6, §7.1, §7.3)."""

from __future__ import annotations

from pathlib import Path

import pytest

from harness.core.config import ProblemLockSpec, RunConfig, StopConditions
from harness.core.schemas import (
    PaperVerdictOutput,
    RegisterPacket,
    SchedulerOutput,
    SchemaViolationError,
    TokenUsage,
    ViolationKind,
    ViolationRecord,
)
from harness.memory.archive import ArchiveStore


def test_scheduler_output_rejects_extra_keys_and_empty_split() -> None:
    valid_paper = SchedulerOutput.from_dict({"action": "PAPER", "pid": "P1", "node": "P1.root"})
    assert valid_paper.action.value == "PAPER"

    with pytest.raises(SchemaViolationError, match="unexpected extra keys"):
        SchedulerOutput.from_dict(
            {"action": "PAPER", "pid": "P1", "node": "P1.root", "children": []}
        )

    with pytest.raises(SchemaViolationError, match="at least one child"):
        SchedulerOutput.from_dict(
            {
                "action": "SPLIT",
                "pid": "P1",
                "node": "P1.root",
                "parent_proof_skeleton": "exact h",
                "children": [],
            }
        )


def test_paper_verdict_enforces_k_bound_and_consistency() -> None:
    ok = PaperVerdictOutput.from_dict(
        {"verdict": "PASS", "outline": ["s1", "s2"], "gaps": [], "refs": ["Mathlib.Foo"]},
        max_k=5,
    )
    assert ok.verdict.value == "PASS"

    with pytest.raises(SchemaViolationError, match="exceeds k=2"):
        PaperVerdictOutput.from_dict(
            {"verdict": "PASS", "outline": ["s1", "s2", "s3"], "gaps": [], "refs": []},
            max_k=2,
        )

    with pytest.raises(SchemaViolationError, match="empty gaps"):
        PaperVerdictOutput.from_dict(
            {"verdict": "PASS", "outline": ["s1"], "gaps": ["leftover gap"], "refs": []},
            max_k=5,
        )

    with pytest.raises(SchemaViolationError, match="at least one gap"):
        PaperVerdictOutput.from_dict(
            {"verdict": "GAP", "outline": ["s1"], "gaps": [], "refs": []},
            max_k=5,
        )

    with pytest.raises(SchemaViolationError, match="requires a non-empty reason"):
        PaperVerdictOutput.from_dict(
            {"verdict": "FALSE", "outline": [], "gaps": [], "refs": []},
            max_k=5,
        )


def test_token_usage_forbids_estimates_and_bool_as_int() -> None:
    # Null tokens allowed when CLI does not report them
    null_tok = TokenUsage.from_dict(
        {"input": None, "cached_input": None, "output": None, "reasoning": None, "source": None}
    )
    assert null_tok.source is None

    # Non-null counts with null source are forbidden (no estimates)
    with pytest.raises(SchemaViolationError, match="no estimates"):
        TokenUsage.from_dict(
            {"input": 100, "cached_input": None, "output": 50, "reasoning": None, "source": None}
        )

    # Disallowed source string
    with pytest.raises(SchemaViolationError, match="cli_reported"):
        TokenUsage.from_dict(
            {"input": 100, "cached_input": 0, "output": 50, "reasoning": 0, "source": "estimated"}
        )

    # Python bool must never be accepted as int
    with pytest.raises(SchemaViolationError, match="expected int"):
        TokenUsage.from_dict(
            {"input": True, "cached_input": 0, "output": 0, "reasoning": 0, "source": "cli_reported"}
        )


def test_register_packet_rejects_more_than_3_errors_or_informal_leak() -> None:
    with pytest.raises(SchemaViolationError, match="at most 3"):
        RegisterPacket(
            node="P1.n1",
            lean_stmt="lemma l : True := sorry",
            outline=["trivial"],
            refs=[],
            last_errors=["e1", "e2", "e3", "e4"],
            write_path="Work/P1.n1/Attempt.lean",
        )

    with pytest.raises(SchemaViolationError, match="unexpected extra keys"):
        RegisterPacket.from_dict(
            {
                "node": "P1.n1",
                "lean_stmt": "lemma l : True := sorry",
                "outline": ["trivial"],
                "refs": [],
                "last_errors": [],
                "write_path": "Work/P1.n1/Attempt.lean",
                "informal": "leaked prose",
            }
        )


def test_schema_violation_records_to_violations_jsonl(tmp_path: Path) -> None:
    archive = ArchiveStore(tmp_path)
    try:
        SchedulerOutput.from_dict({"action": "INVALID"})
    except SchemaViolationError as exc:
        archive.append_violation(
            ViolationRecord(
                ts="2026-12-08T10:00:00Z",
                call_id="c000042",
                role="scheduler",
                kind=ViolationKind.SCHEMA,
                detail=str(exc),
            )
        )

    violations = archive.read_violations()
    assert len(violations) == 1
    assert violations[0].kind == ViolationKind.SCHEMA
    assert violations[0].call_id == "c000042"


def test_stop_conditions_example_loads_and_run_config_roundtrips(tmp_path: Path) -> None:
    cfg_path = Path(__file__).resolve().parents[1] / "configs" / "stop_conditions.example.json"
    sc = StopConditions.load(cfg_path)
    assert sc.k_max_outline_steps == 5
    assert sc.max_lean_attempts == 12
    assert sc.max_no_progress_cycles == 30

    run_cfg = RunConfig(
        run_id="r01",
        harness_sha="111111",
        gate_sha="222222",
        problems=[
            ProblemLockSpec(
                pid="P1",
                target_sha="aaa",
                negation_sha="bbb",
                non_vacuity_sha="ccc",
                informal_sha="ddd",
                lit_brief_sha="eee",
            )
        ],
        stop_conditions=sc,
        auto_push_remote="origin",
        auto_push_branch="runs/r01",
        created_at="2026-12-08T17:00:00Z",
    )
    out = tmp_path / "run_config.json"
    run_cfg.save(out)
    loaded = RunConfig.load(out)
    assert loaded == run_cfg
    assert loaded.config_sha() == run_cfg.config_sha()
