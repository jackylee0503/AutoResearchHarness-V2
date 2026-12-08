"""Phase 5: `harness replay` restores the final SSD with a 100% identical hash (plan §10-3).

Contract:
- At run end the runner writes `<run_dir>/final_state.json`:
  {"ssd_hash": str, "outcomes": {pid: outcome}, "events": int, "last_event_hash": str}
  (rewritten on every resume, so it always describes the latest run end).
- `harness replay --run-dir R [--expect-hash H]` prints JSON with "ssd_hash", "outcomes", "events" and
  "matches_final_state" (bool | null when there is no final_state.json and no --expect-hash).
  Exit 0 when the rebuilt hash matches (H, or final_state.json's), 1 on mismatch, and 1 (not a
  traceback) when the hash chain or the on-disk SSD fails verification.
- Replay also checks every ssd/results file against the `result_sha` of its gate PASS event
  (see test_library_promotion.py): today's projection check does not look inside result files.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest
from phase5_support import EXPECTED, SCENARIOS, harness_cli

from harness.memory.events import EventStore
from harness.memory.ssd import ssd_state_hash


def run_scenario(name: str, tmp: Path) -> Path:
    runner = SCENARIOS[name](tmp)
    outcomes = runner.run()
    assert {p: o.value for p, o in outcomes.items()} == EXPECTED[name]
    return runner.cfg.run_dir


def final_state(run_dir: Path) -> dict:
    return json.loads((run_dir / "final_state.json").read_text(encoding="utf-8"))


@pytest.mark.parametrize("name", sorted(SCENARIOS))
def test_final_state_matches_replay(name: str, tmp_path: Path) -> None:
    run_dir = run_scenario(name, tmp_path)
    fs = final_state(run_dir)
    records, state = EventStore(run_dir).replay(verify_disk_ssd=True)

    assert fs["ssd_hash"] == ssd_state_hash(state)
    assert fs["events"] == len(records)
    assert fs["last_event_hash"] == records[-1].event_hash
    assert fs["outcomes"] == EXPECTED[name]


@pytest.mark.parametrize("name", ["control", "split", "partial"])
def test_cli_replay_confirms_hash(name: str, tmp_path: Path) -> None:
    run_dir = run_scenario(name, tmp_path)
    res = harness_cli("replay", "--run-dir", str(run_dir))
    assert res.returncode == 0, res.stderr
    out = json.loads(res.stdout)
    assert out["matches_final_state"] is True
    assert out["ssd_hash"] == final_state(run_dir)["ssd_hash"]
    assert out["outcomes"] == EXPECTED[name]


@pytest.mark.parametrize("name", ["control", "split", "retry"])
def test_same_script_gives_same_hash_in_another_directory(name: str, tmp_path: Path) -> None:
    a = run_scenario(name, tmp_path / "a")
    b = run_scenario(name, tmp_path / "b")
    assert final_state(a)["ssd_hash"] == final_state(b)["ssd_hash"]


def test_replay_of_a_copied_run_dir_matches(tmp_path: Path) -> None:
    import shutil

    run_dir = run_scenario("control", tmp_path / "orig")
    copy = tmp_path / "elsewhere" / "r01"
    shutil.copytree(run_dir, copy)
    assert harness_cli("replay", "--run-dir", str(copy)).returncode == 0


def test_wrong_expected_hash_fails(tmp_path: Path) -> None:
    run_dir = run_scenario("solved", tmp_path)
    res = harness_cli("replay", "--run-dir", str(run_dir), "--expect-hash", "0" * 64)
    assert res.returncode == 1
    assert json.loads(res.stdout)["matches_final_state"] is False


def test_truncated_event_log_is_a_mismatch(tmp_path: Path) -> None:
    run_dir = run_scenario("retry", tmp_path)
    events = run_dir / "logs" / "events.jsonl"
    lines = events.read_text(encoding="utf-8").splitlines(keepends=True)
    events.write_text("".join(lines[:-1]), encoding="utf-8")  # chain still valid, history shorter
    res = harness_cli("replay", "--run-dir", str(run_dir))
    assert res.returncode == 1


def test_tampered_result_fails_cleanly(tmp_path: Path) -> None:
    run_dir = run_scenario("solved", tmp_path)
    result = run_dir / "ssd" / "results" / "P1" / "P1.root.lean"
    result.write_text(result.read_text(encoding="utf-8") + "axiom cheat : False\n", encoding="utf-8")
    res = harness_cli("replay", "--run-dir", str(run_dir))
    assert res.returncode == 1
    assert "Traceback" not in res.stderr


def test_tampered_event_fails_cleanly(tmp_path: Path) -> None:
    run_dir = run_scenario("solved", tmp_path)
    events = run_dir / "logs" / "events.jsonl"
    events.write_text(events.read_text(encoding="utf-8").replace('"PASS"', '"FAIL"', 1), encoding="utf-8")
    res = harness_cli("replay", "--run-dir", str(run_dir))
    assert res.returncode == 1
    assert "Traceback" not in res.stderr


def test_resume_rewrites_final_state(tmp_path: Path) -> None:
    first = SCENARIOS["retry"](tmp_path, max_cycles=1)
    first.run()
    before = final_state(first.cfg.run_dir)
    second = SCENARIOS["retry"](tmp_path)  # same run_dir: resumes from events.jsonl
    second.run()
    after = final_state(second.cfg.run_dir)
    assert after["events"] >= before["events"]
    _, state = EventStore(second.cfg.run_dir).replay(verify_disk_ssd=True)
    assert after["ssd_hash"] == ssd_state_hash(state)
