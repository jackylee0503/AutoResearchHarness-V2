"""Phase 4: post-run evaluation (§7.4) computed only from logs/{events,calls,violations}.jsonl.

Contract (`harness.eval`):
- `evaluate_run(run_dir) -> dict`: JSON-serializable, deterministic, reads nothing but `logs/`.
    problems[pid]      = {"outcome", "calls", "duration_s", "tokens"}; scheduler calls (pid "*") pick
                         the problem, so like stop.py they count only toward the run totals
    stages[stage]      = {"calls", "duration_s", "tokens"}, stage ∈ scheduler | paper | redteam | lean
                         (paper = paper.sketchA/B + paper.attackA/B)
    tokens             = {"input", "cached_input", "output", "reasoning", "unreported_calls"}: sums of
                         `cli_reported` calls only (a null field counts as 0); calls with
                         `source: null` are counted in unreported_calls and never estimated.
    paper_verdicts     = {"PASS": n, "GAP": n, "FALSE": n}          (from paper_verdict events)
    assembly           = {"checks": n, "passed": n, "pass_rate": float | None}  (split_check events)
    gate               = {"attempts_per_leaf": {node: n}, "results": {"PASS"|"FAIL"|"VIOLATION": n},
                          "fail_by_source": {source: n}}            (non-PASS gate events by detail.source)
    violations         = {"total": n, "by_role": {}, "by_model": {}, "by_kind": {}}
                         (model joined via call_id → calls.jsonl; no call → "runner")
    pools[pool]        = {"calls": n, "ok": n, "success_rate": float}   (exit == "ok")
- `render_markdown(report) -> str`.
- `harness eval --run-dir R [--out DIR]` writes DIR/report.json and DIR/report.md (DIR = R/eval).
"""

from __future__ import annotations

import json
import shutil
from pathlib import Path

import pytest
from test_e2e_mock_cycle import (
    ATTEMPT,
    GOOD_PROOF,
    SPLIT_TARGET,
    _run_split_scenario,
    base_script,
    make_runner,
    split_script,
)


def evaluate_run(run_dir: Path) -> dict:
    # Imported per call: until harness.eval exists each test fails alone, collection still works.
    from harness.eval import evaluate_run as impl

    return impl(run_dir)


def render_markdown(report: dict) -> str:
    from harness.eval import render_markdown as impl

    return impl(report)


SORRY_PROOF = "theorem target (a b : Nat) : a + b = b + a := sorry\n"
TOK = {"input": 100, "cached_input": 20, "output": 10, "reasoning": 5}


def with_tokens(script: dict) -> dict:
    out = {}
    for role, steps in script.items():
        out[role] = [{**(s if isinstance(s, dict) else {"stdout": s}), "tokens": dict(TOK)} for s in steps]
    return out


@pytest.fixture
def solved_with_retry(tmp_path: Path) -> Path:
    script = base_script()
    script["lean"] = [{"writes": {ATTEMPT: SORRY_PROOF}}, {"writes": {ATTEMPT: GOOD_PROOF}}]
    runner = make_runner(tmp_path, with_tokens(script))
    runner.run()
    return runner.cfg.run_dir


def test_problem_outcome_and_totals(solved_with_retry: Path) -> None:
    report = evaluate_run(solved_with_retry)
    p1 = report["problems"]["P1"]
    assert p1["outcome"] == "SOLVED"
    assert p1["calls"] == 5  # 2 paper sketches, redteam, lean ×2 (the scheduler call has pid "*")
    assert p1["duration_s"] >= 0
    assert p1["tokens"] == {"input": 500, "cached_input": 100, "output": 50, "reasoning": 25,
                            "unreported_calls": 0}
    assert report["tokens"] == {"input": 600, "cached_input": 120, "output": 60, "reasoning": 30,
                                "unreported_calls": 0}


def test_stage_breakdown(solved_with_retry: Path) -> None:
    stages = evaluate_run(solved_with_retry)["stages"]
    assert set(stages) == {"scheduler", "paper", "redteam", "lean"}
    assert {s: v["calls"] for s, v in stages.items()} == {"scheduler": 1, "paper": 2, "redteam": 1, "lean": 2}
    assert stages["paper"]["tokens"]["input"] == 200
    assert stages["lean"]["tokens"]["output"] == 20


def test_paper_gate_and_pool_metrics(solved_with_retry: Path) -> None:
    report = evaluate_run(solved_with_retry)
    assert report["paper_verdicts"] == {"PASS": 1, "GAP": 0, "FALSE": 0}
    assert report["gate"]["attempts_per_leaf"] == {"P1.root": 2}
    assert report["gate"]["results"] == {"PASS": 1, "FAIL": 1, "VIOLATION": 0}
    assert report["gate"]["fail_by_source"] == {"gate": 1}
    assert report["assembly"] == {"checks": 0, "passed": 0, "pass_rate": None}
    # pools.json in the mock fixture: mockA = scheduler + A-side sketch, mockB = B-side sketch + lean.
    assert {p: v["calls"] for p, v in report["pools"].items()} == {"mockA": 2, "mockB": 3, "mockC": 1}
    assert all(v["success_rate"] == 1.0 for v in report["pools"].values())
    assert report["violations"]["total"] == 0


def test_unreported_tokens_are_counted_not_estimated(tmp_path: Path) -> None:
    runner = make_runner(tmp_path, base_script())  # mock steps without "tokens" → source null
    runner.run()
    tokens = evaluate_run(runner.cfg.run_dir)["tokens"]
    assert tokens == {"input": 0, "cached_input": 0, "output": 0, "reasoning": 0, "unreported_calls": 5}


def test_violations_by_role_model_and_kind(tmp_path: Path) -> None:
    script = base_script()
    script["lean"] = [{"writes": {ATTEMPT: GOOD_PROOF, "Library/Locked.lean": "axiom cheat : False\n"}}]
    runner = make_runner(tmp_path, script, max_lean_attempts=1)
    runner.run()
    report = evaluate_run(runner.cfg.run_dir)
    assert report["problems"]["P1"]["outcome"] == "FAILED"
    assert report["violations"] == {"total": 1, "by_role": {"lean": 1}, "by_model": {"mock": 1},
                                    "by_kind": {"write_outside": 1}}
    assert report["gate"]["fail_by_source"] == {"workspace": 1}


def test_schema_error_lowers_pool_success_rate(tmp_path: Path) -> None:
    script = base_script()
    script["scheduler"] *= 2
    for role in ("paper.sketchA", "paper.sketchB", "paper.attackA", "paper.attackB"):
        script[role] *= 2
    script["redteam"] = [{"stdout": {"verdict": "PASS", "outline": [], "gaps": [], "refs": []}},
                         *script["redteam"]]
    runner = make_runner(tmp_path, script)
    runner.run()
    report = evaluate_run(runner.cfg.run_dir)
    assert report["pools"]["mockC"] == {"calls": 2, "ok": 1, "success_rate": 0.5}
    assert report["violations"]["by_kind"] == {"schema": 1}
    assert report["violations"]["by_role"] == {"redteam": 1}


def test_split_assembly_rate_accepted(tmp_path: Path) -> None:
    run_dir = _run_split_scenario(tmp_path).cfg.run_dir
    report = evaluate_run(run_dir)
    assert report["assembly"] == {"checks": 1, "passed": 1, "pass_rate": 1.0}
    assert report["problems"]["P1"]["outcome"] == "SOLVED"
    assert set(report["gate"]["attempts_per_leaf"]) == {"P1.n1", "P1.n2"}  # root closed by assembly


def test_split_assembly_rate_rejected(tmp_path: Path) -> None:
    script = split_script()
    bad_split = json.loads(json.dumps(script["scheduler"][1]))
    bad_split["stdout"]["parent_proof_skeleton"] = "FAKE_ERROR"
    script["scheduler"] = [script["scheduler"][0], bad_split, bad_split]
    runner = make_runner(tmp_path, script, max_gap_loops=2, problems={"P1/Target.lean": SPLIT_TARGET})
    runner.run()
    assert evaluate_run(runner.cfg.run_dir)["assembly"] == {"checks": 2, "passed": 0, "pass_rate": 0.0}


def test_reads_only_logs(solved_with_retry: Path, tmp_path: Path) -> None:
    only_logs = tmp_path / "copy"
    shutil.copytree(solved_with_retry / "logs", only_logs / "logs")
    assert evaluate_run(only_logs) == evaluate_run(solved_with_retry)


def test_deterministic_and_json_serializable(solved_with_retry: Path) -> None:
    a, b = evaluate_run(solved_with_retry), evaluate_run(solved_with_retry)
    assert json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


def test_markdown_mentions_outcomes_and_violations(solved_with_retry: Path) -> None:
    md = render_markdown(evaluate_run(solved_with_retry))
    assert md.lstrip().startswith("#")
    for needle in ("P1", "SOLVED", "scheduler", "paper", "redteam", "lean", "mockA"):
        assert needle in md


def test_cli_eval_writes_report_files(solved_with_retry: Path) -> None:
    from harness.cli import main

    assert main(["eval", "--run-dir", str(solved_with_retry)]) == 0
    out = solved_with_retry / "eval"
    assert json.loads((out / "report.json").read_text()) == evaluate_run(solved_with_retry)
    assert "SOLVED" in (out / "report.md").read_text()
