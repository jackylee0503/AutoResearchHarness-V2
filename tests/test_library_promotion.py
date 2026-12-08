"""Phase 5: promote gate-PASSed proofs from results/ into lean_proj/Library/ between runs (§5.7).

Contract:
- Every GATE event with result PASS carries `"result_sha"`: sha256 of the file the runner stored in
  ssd/results/<pid>/<node>.lean (runner change, so the promotion can prove the file is untouched).
- `harness.promote.promote_results(run_dir, lean_proj) -> PromotionReport`
    .promoted: list of Library-relative paths written, e.g. "r01/P1/root.lean"
               (Library/<run_id = run_dir.name>/<pid>/<node id without "<pid>.">.lean)
    .skipped:  same paths already present with identical bytes (idempotent re-run)
    .rejected: {node_or_path: reason} — no gate PASS for it, or sha differs from result_sha
  The event log is replayed with verification first; a broken chain raises (nothing is promoted).
  Only .lean proofs move; nothing natural-language. Library files are never overwritten: same path
  with different bytes raises `PromotionConflict`.
- `harness promote --run-dir R --lean-proj L [--gate-cmd CMD]` prints the report as JSON; with
  --gate-cmd it then runs `CMD lock --lean-proj L` so the gate's lock ledger covers the new files.
  Exit 0 on success, non-zero if the lock step fails.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest
from phase5_support import GOOD_PROOF, NEG_PROOF, SCENARIOS, harness_cli

from harness.core.hashing import sha256_text
from harness.memory.events import EventStore


def promote(run_dir: Path, lean_proj: Path):
    from harness.promote import promote_results

    return promote_results(run_dir, lean_proj)


def finished(name: str, tmp: Path):
    runner = SCENARIOS[name](tmp)
    runner.run()
    return runner.cfg.run_dir, runner.cfg.lean_proj


def library(lean_proj: Path) -> dict[str, str]:
    lib = lean_proj / "Library"
    return {p.relative_to(lib).as_posix(): p.read_text(encoding="utf-8")
            for p in lib.rglob("*.lean") if p.name != "Locked.lean"}


def test_gate_pass_events_record_result_sha(tmp_path: Path) -> None:
    run_dir, _ = finished("split", tmp_path)
    records, _ = EventStore(run_dir).replay()
    passes = [r for r in records if r.event.value == "gate" and r.detail["result"] == "PASS"]
    assert {r.node for r in passes} == {"P1.n1", "P1.n2", "P1.root"}
    for r in passes:
        stored = run_dir / "ssd" / "results" / "P1" / f"{r.node}.lean"
        assert r.detail["result_sha"] == sha256_text(stored.read_text(encoding="utf-8"))


def test_solved_root_is_promoted(tmp_path: Path) -> None:
    run_dir, lean_proj = finished("solved", tmp_path)
    report = promote(run_dir, lean_proj)
    assert report.promoted == ["r01/P1/root.lean"]
    assert report.rejected == {}
    assert library(lean_proj) == {"r01/P1/root.lean": GOOD_PROOF}


def test_split_promotes_leaves_and_assembled_root(tmp_path: Path) -> None:
    run_dir, lean_proj = finished("split", tmp_path)
    report = promote(run_dir, lean_proj)
    assert sorted(report.promoted) == ["r01/P1/n1.lean", "r01/P1/n2.lean", "r01/P1/root.lean"]
    root = library(lean_proj)["r01/P1/root.lean"]
    assert "theorem step1" in root and "sorry" not in root


def test_partial_promotes_only_proved_leaf(tmp_path: Path) -> None:
    run_dir, lean_proj = finished("partial", tmp_path)
    report = promote(run_dir, lean_proj)
    assert report.promoted == ["r01/P1/n1.lean"]
    assert set(library(lean_proj)) == {"r01/P1/n1.lean"}


def test_disproof_is_promoted_as_negation_lemma(tmp_path: Path) -> None:
    run_dir, lean_proj = finished("disproved", tmp_path)
    assert promote(run_dir, lean_proj).promoted == ["r01/P1/neg.lean"]
    assert library(lean_proj)["r01/P1/neg.lean"] == NEG_PROOF


def test_failed_run_promotes_nothing(tmp_path: Path) -> None:
    run_dir, lean_proj = finished("write_outside", tmp_path)
    report = promote(run_dir, lean_proj)
    assert report.promoted == [] and library(lean_proj) == {}


def test_result_edited_after_run_is_rejected(tmp_path: Path) -> None:
    run_dir, lean_proj = finished("split", tmp_path)
    leaf = run_dir / "ssd" / "results" / "P1" / "P1.n1.lean"
    leaf.write_text(leaf.read_text(encoding="utf-8") + "axiom cheat : False\n", encoding="utf-8")
    report = promote(run_dir, lean_proj)
    assert "r01/P1/n1.lean" not in report.promoted
    assert "sha" in report.rejected["P1.n1"]
    assert "r01/P1/n1.lean" not in library(lean_proj)


def test_planted_result_without_gate_pass_is_rejected(tmp_path: Path) -> None:
    run_dir, lean_proj = finished("solved", tmp_path)
    planted = run_dir / "ssd" / "results" / "P1" / "P1.extra.lean"
    planted.write_text("theorem extra : True := trivial\n", encoding="utf-8")
    report = promote(run_dir, lean_proj)
    assert report.promoted == ["r01/P1/root.lean"]
    assert any("P1.extra" in k for k in report.rejected)


def test_second_promotion_is_idempotent(tmp_path: Path) -> None:
    run_dir, lean_proj = finished("solved", tmp_path)
    promote(run_dir, lean_proj)
    again = promote(run_dir, lean_proj)
    assert again.promoted == [] and again.skipped == ["r01/P1/root.lean"]
    assert library(lean_proj) == {"r01/P1/root.lean": GOOD_PROOF}


def test_existing_library_file_is_never_overwritten(tmp_path: Path) -> None:
    from harness.promote import PromotionConflict

    run_dir, lean_proj = finished("solved", tmp_path)
    clash = lean_proj / "Library" / "r01" / "P1" / "root.lean"
    clash.parent.mkdir(parents=True)
    clash.write_text("-- someone else's lemma\n", encoding="utf-8")
    with pytest.raises(PromotionConflict):
        promote(run_dir, lean_proj)
    assert clash.read_text(encoding="utf-8") == "-- someone else's lemma\n"


def test_broken_event_chain_promotes_nothing(tmp_path: Path) -> None:
    run_dir, lean_proj = finished("solved", tmp_path)
    events = run_dir / "logs" / "events.jsonl"
    events.write_text(events.read_text(encoding="utf-8").replace('"PASS"', '"FAIL"', 1), encoding="utf-8")
    with pytest.raises(Exception):  # noqa: B017 - any verification error, as long as nothing moves
        promote(run_dir, lean_proj)
    assert library(lean_proj) == {}


_LOCK_STUB = """
import json, pathlib, sys
pathlib.Path(sys.argv[1]).write_text(json.dumps(sys.argv[2:]))
sys.exit(int(sys.argv[2]) if sys.argv[2].isdigit() else 0)
"""


@pytest.mark.parametrize("exit_code", [0, 1])
def test_cli_promote_then_gate_lock(tmp_path: Path, exit_code: int) -> None:
    run_dir, lean_proj = finished("solved", tmp_path / "run")
    stub = tmp_path / "gate_stub.py"
    stub.write_text(_LOCK_STUB)
    record = tmp_path / "lock_args.json"
    gate_cmd = f"{sys.executable} {stub} {record} {exit_code}"

    res = harness_cli("promote", "--run-dir", str(run_dir), "--lean-proj", str(lean_proj),
                      "--gate-cmd", gate_cmd)

    assert json.loads(record.read_text())[1:] == ["lock", "--lean-proj", str(lean_proj)]
    assert "r01/P1/root.lean" in library(lean_proj)
    if exit_code == 0:
        assert res.returncode == 0, res.stderr
        assert json.loads(res.stdout)["promoted"] == ["r01/P1/root.lean"]
    else:
        assert res.returncode != 0
