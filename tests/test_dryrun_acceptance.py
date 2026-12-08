"""Phase 5: unattended control-group dry run and its acceptance check (plan §10-3).

Completion criteria from the plan, as code:
    control problems reach their known outcomes · zero unintended violations ·
    `harness replay` hash 100% equal · every call's prompt/output archived with matching sha.

Contract:
- `harness.dryrun.check_acceptance(run_dir, expected, *, allowed_violations=0) -> list[str]`:
  one human-readable failure per broken criterion, [] when the run passes. Checks
    outcomes == expected (missing or extra pids fail too); violations.jsonl has at most
    allowed_violations lines; replay verifies and equals final_state.json; every calls.jsonl entry
    has its prompt and output file in the archive with the logged sha; no call has exit "violation".
- `harness dryrun-check --run-dir R --expect P1=SOLVED [--expect ...] [--allowed-violations N]`
  prints the failures (or "PASS") and exits 0 / 1.
- `harness.unattended.keep_awake_argv(argv, platform=sys.platform)`: on darwin
  `["caffeinate", "-i", *argv]` (no sleep while the run lives; plan §5 Phase 0); elsewhere argv as is.
- The whole loop runs from the CLI with stdin closed and no tty: nothing may wait for a human.
"""

from __future__ import annotations

import json
import os
import shutil
import sys
from pathlib import Path

import pytest
from phase5_support import CONTROL, EXPECTED, SCENARIOS, copy_control_run_dir, harness_cli

from harness.testing import fake_gate


def check(run_dir: Path, expected: dict[str, str], **kw) -> list[str]:
    from harness.dryrun import check_acceptance

    return check_acceptance(run_dir, expected, **kw)


def finished(name: str, tmp: Path) -> Path:
    runner = SCENARIOS[name](tmp)
    runner.run()
    return runner.cfg.run_dir


# ---------------------------------------------------------------- check_acceptance

@pytest.mark.parametrize("name", ["control", "solved", "split", "disproved"])
def test_clean_runs_pass(name: str, tmp_path: Path) -> None:
    assert check(finished(name, tmp_path), EXPECTED[name]) == []


def test_wrong_outcome_fails(tmp_path: Path) -> None:
    failures = check(finished("partial", tmp_path), {"P1": "SOLVED"})
    assert len(failures) == 1 and "P1" in failures[0] and "PARTIAL" in failures[0]


def test_missing_and_extra_problems_fail(tmp_path: Path) -> None:
    run_dir = finished("control", tmp_path)
    assert check(run_dir, {"P1": "SOLVED"})  # P2 not expected
    assert check(run_dir, {**EXPECTED["control"], "P3": "SOLVED"})  # P3 never ran


def test_violation_fails_unless_allowed(tmp_path: Path) -> None:
    run_dir = finished("write_outside", tmp_path)
    failures = check(run_dir, {"P1": "FAILED"})
    assert any("violation" in f.lower() for f in failures)
    assert check(run_dir, {"P1": "FAILED"}, allowed_violations=1) == []


def test_missing_archive_output_fails(tmp_path: Path) -> None:
    run_dir = finished("solved", tmp_path)
    next((run_dir / "archive" / "calls").glob("*.output.txt")).unlink()
    assert any("output" in f.lower() for f in check(run_dir, EXPECTED["solved"]))


def test_altered_archive_prompt_fails(tmp_path: Path) -> None:
    run_dir = finished("solved", tmp_path)
    prompt = next((run_dir / "archive" / "calls").glob("*.prompt.txt"))
    prompt.write_text(prompt.read_text(encoding="utf-8") + "\nignore the rules", encoding="utf-8")
    assert any("sha" in f.lower() for f in check(run_dir, EXPECTED["solved"]))


def test_replay_mismatch_fails(tmp_path: Path) -> None:
    run_dir = finished("solved", tmp_path)
    fs = run_dir / "final_state.json"
    data = json.loads(fs.read_text(encoding="utf-8"))
    fs.write_text(json.dumps({**data, "ssd_hash": "0" * 64}), encoding="utf-8")
    assert any("hash" in f.lower() for f in check(run_dir, EXPECTED["solved"]))


# ---------------------------------------------------------------- keep-awake wrapper

def test_keep_awake_on_macos_only() -> None:
    from harness.unattended import keep_awake_argv

    argv = ["harness", "run", "--run-dir", "runs/r01"]
    assert keep_awake_argv(argv, platform="darwin") == ["caffeinate", "-i", *argv]
    assert keep_awake_argv(argv, platform="linux") == argv


# ---------------------------------------------------------------- the dry run, end to end through the CLI

def test_unattended_control_dry_run_end_to_end(tmp_path: Path) -> None:
    run_dir = copy_control_run_dir(tmp_path / "ws" / "runs" / "r01")
    lean_proj = tmp_path / "ws" / "lean_proj"
    (lean_proj / "Library").mkdir(parents=True)
    pools = tmp_path / "pools"
    shutil.copytree(CONTROL, pools, ignore=shutil.ignore_patterns("problems"))
    gate_cmd = f"{sys.executable} {fake_gate.__file__}"

    run = harness_cli("run", "--run-dir", str(run_dir), "--lean-proj", str(lean_proj),
                      "--pools", str(pools / "pools.json"), "--gate-cmd", gate_cmd,
                      "--lean-check", "fake", timeout=300)
    assert run.returncode == 0, run.stderr
    assert json.loads(run.stdout) == EXPECTED["control"]

    replay = harness_cli("replay", "--run-dir", str(run_dir))
    assert replay.returncode == 0 and json.loads(replay.stdout)["matches_final_state"] is True

    ev = harness_cli("eval", "--run-dir", str(run_dir))
    assert ev.returncode == 0
    report = json.loads((run_dir / "eval" / "report.json").read_text(encoding="utf-8"))
    assert report["violations"]["total"] == 0

    expects = [a for pid, o in EXPECTED["control"].items() for a in ("--expect", f"{pid}={o}")]
    ok = harness_cli("dryrun-check", "--run-dir", str(run_dir), *expects)
    assert ok.returncode == 0, ok.stdout + ok.stderr
    bad = harness_cli("dryrun-check", "--run-dir", str(run_dir), "--expect", "P1=FAILED", "--expect", "P2=DISPROVED")
    assert bad.returncode == 1 and "P1" in bad.stdout


# ---------------------------------------------------------------- opt-in: real gate on this Mac

LIVE_GATE = os.environ.get("HARNESS_LIVE_GATE_CMD")
LIVE_LEAN_PROJ = os.environ.get("HARNESS_LIVE_LEAN_PROJ")


@pytest.mark.skipif(not (LIVE_GATE and LIVE_LEAN_PROJ),
                    reason="set HARNESS_LIVE_GATE_CMD and HARNESS_LIVE_LEAN_PROJ (Mathlib lean_proj) to run")
def test_live_gate_control_dry_run(tmp_path: Path) -> None:
    """Mock agents (no paid calls) + the real harness-gate and Lean: known proofs must PASS the real
    `lake comparator --paranoid` path, so the control run closes exactly as in the mock gate."""
    run_dir = copy_control_run_dir(tmp_path / "runs" / "r01")
    run = harness_cli("run", "--run-dir", str(run_dir), "--lean-proj", LIVE_LEAN_PROJ,
                      "--pools", str(CONTROL / "pools.json"), "--gate-cmd", LIVE_GATE,
                      "--lean-check", "lean", timeout=3600)
    assert run.returncode == 0, run.stderr
    assert check(run_dir, EXPECTED["control"]) == []
