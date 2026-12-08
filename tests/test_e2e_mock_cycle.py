"""Walking skeleton: ① runner → ② scheduler → ③ paper → ④ sprint → gate, with mock agents and the
fake gate. Zero paid calls. Covers SOLVED, retry with gate errors fed back, write-scope violation
→ BLOCKED → FAILED, schema violation, and crash-resume from events.jsonl.
"""

from __future__ import annotations

import json
import shutil
import sys
from pathlib import Path

import harness.testing.fake_gate as fake_gate_module
from harness.core.schemas import CallExit, ProblemOutcome, RoleKind, ViolationKind
from harness.gate_client import GateClient
from harness.memory.archive import ArchiveStore
from harness.memory.events import EventStore
from harness.pools.router import load_router
from harness.runner import Runner, RunnerConfig

FIXTURES = Path(__file__).parent / "fixtures" / "mock_demo"
PROMPTS = Path(__file__).parents[1] / "prompts"
GOOD_PROOF = "theorem target (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
ATTEMPT = "Work/P1.root/Attempt.lean"


def base_script() -> dict:
    return json.loads((FIXTURES / "script_solved.json").read_text(encoding="utf-8"))


def make_runner(tmp: Path, script: dict, **cfg_overrides) -> Runner:
    run_dir = tmp / "runs" / "r01"
    if not (run_dir / "problems").exists():
        shutil.copytree(FIXTURES / "problems", run_dir / "problems")
    lean_proj = tmp / "lean_proj"
    (lean_proj / "Library").mkdir(parents=True, exist_ok=True)
    (lean_proj / "Library" / "Locked.lean").write_text("-- locked library\n", encoding="utf-8")

    pools = json.loads((FIXTURES / "pools.json").read_text(encoding="utf-8"))
    (tmp / "script.json").write_text(json.dumps(script), encoding="utf-8")
    for spec in pools["pools"].values():
        spec["script"] = "script.json"
    (tmp / "pools.json").write_text(json.dumps(pools), encoding="utf-8")

    cfg = RunnerConfig(run_id="r01", run_dir=run_dir, lean_proj=lean_proj, prompts_dir=PROMPTS,
                       harness_sha="test", **cfg_overrides)
    gate = GateClient([sys.executable, fake_gate_module.__file__])
    return Runner(cfg, load_router(tmp / "pools.json"), gate)


def roles_called(run_dir: Path) -> list[str]:
    return [c.role.value for c in ArchiveStore(run_dir).read_call_logs()]


def test_single_cycle_reaches_solved(tmp_path: Path) -> None:
    runner = make_runner(tmp_path, base_script())
    assert runner.run() == {"P1": ProblemOutcome.SOLVED}

    run_dir = runner.cfg.run_dir
    assert roles_called(run_dir) == [
        "scheduler", "paper.sketchA", "paper.sketchB", "paper.attackA", "paper.attackB", "redteam", "lean",
    ]
    records, _ = EventStore(run_dir).replay(verify_disk_ssd=True)
    assert [r.event.value for r in records] == ["problem_init", "paper_verdict", "gate"]
    assert {r.cycle for r in records[1:]} == {1}
    assert (run_dir / "ssd" / "results" / "P1" / "P1.root.lean").read_text() == GOOD_PROOF
    assert ArchiveStore(run_dir).read_violations() == []

    calls = ArchiveStore(run_dir).read_call_logs()
    lean_call = calls[-1]
    assert lean_call.pool != calls[0].pool  # lean ≠ scheduler pool
    prompt = (run_dir / lean_call.instruction.prompt_path).read_text()
    assert "Nat.add_comm" in prompt and "Addition of natural numbers" not in prompt  # Register is Lean-only


def test_gate_fail_retries_without_scheduler_and_feeds_errors_back(tmp_path: Path) -> None:
    script = base_script()
    script["lean"] = [
        {"writes": {ATTEMPT: "theorem target (a b : Nat) : a + b = b + a := sorry\n"}},
        {"writes": {ATTEMPT: GOOD_PROOF}},
    ]
    runner = make_runner(tmp_path, script)
    assert runner.run() == {"P1": ProblemOutcome.SOLVED}

    run_dir = runner.cfg.run_dir
    assert roles_called(run_dir).count("scheduler") == 1  # cycle 2 skipped ②③ (LEAF_READY)
    second_lean = ArchiveStore(run_dir).read_call_logs()[-1]
    assert second_lean.cycle == 2
    assert "declaration uses 'sorry'" in (run_dir / second_lean.instruction.prompt_path).read_text()


def test_write_outside_scope_is_rolled_back_and_blocks_node(tmp_path: Path) -> None:
    script = base_script()
    script["lean"] = [{"writes": {ATTEMPT: GOOD_PROOF, "Library/Locked.lean": "axiom cheat : False\n"}}]
    runner = make_runner(tmp_path, script, max_lean_attempts=1)
    assert runner.run() == {"P1": ProblemOutcome.FAILED}

    lean_proj, run_dir = runner.cfg.lean_proj, runner.cfg.run_dir
    assert (lean_proj / "Library" / "Locked.lean").read_text() == "-- locked library\n"
    violations = ArchiveStore(run_dir).read_violations()
    assert [v.kind for v in violations] == [ViolationKind.WRITE_OUTSIDE]
    _, state = EventStore(run_dir).replay(verify_disk_ssd=True)
    assert state.blueprints["P1"].nodes["P1.root"].status.value == "BLOCKED"
    assert [f.kind.value for f in state.failures["P1"]] == ["BLOCKED"]


def test_redteam_schema_error_is_logged_and_cycle_is_spent(tmp_path: Path) -> None:
    script = base_script()
    script["scheduler"] *= 2
    for role in ("paper.sketchA", "paper.sketchB", "paper.attackA", "paper.attackB"):
        script[role] *= 2
    script["redteam"] = [{"stdout": {"verdict": "PASS", "outline": [], "gaps": [], "refs": []}},
                         *script["redteam"]]
    runner = make_runner(tmp_path, script)
    assert runner.run() == {"P1": ProblemOutcome.SOLVED}

    run_dir = runner.cfg.run_dir
    calls = ArchiveStore(run_dir).read_call_logs()
    bad = [c for c in calls if c.exit == CallExit.SCHEMA_ERROR]
    assert len(bad) == 1 and bad[0].role == RoleKind.REDTEAM and bad[0].cycle == 1
    assert [v.kind for v in ArchiveStore(run_dir).read_violations()] == [ViolationKind.SCHEMA]


def test_resume_after_stop_continues_from_events(tmp_path: Path) -> None:
    script = base_script()
    script["lean"] = [{"writes": {ATTEMPT: "theorem target (a b : Nat) : a + b = b + a := sorry\n"}}]
    first = make_runner(tmp_path, script, max_cycles=1)
    first_outcome = first.run()
    assert first_outcome == {"P1": ProblemOutcome.FAILED}  # closed by max_cycles

    records, _ = EventStore(first.cfg.run_dir).replay()
    assert records[-1].event.value == "stop_check"


def test_resume_mid_run_picks_up_next_cycle(tmp_path: Path) -> None:
    script = base_script()
    script["lean"] = [{"writes": {ATTEMPT: "theorem target (a b : Nat) : a + b = b + a := sorry\n"}}]
    first = make_runner(tmp_path, script)
    state = first._init_problems()
    first.run_cycle(1, state)  # simulates a crash right after cycle 1

    resumed = make_runner(tmp_path, {"lean": [{"writes": {ATTEMPT: GOOD_PROOF}}]})
    assert resumed.run() == {"P1": ProblemOutcome.SOLVED}
    last = ArchiveStore(resumed.cfg.run_dir).read_call_logs()[-1]
    assert last.role == RoleKind.LEAN and last.cycle == 2


def test_informal_false_on_root_keeps_root_open(tmp_path: Path) -> None:
    script = base_script()
    for role in ("scheduler", "paper.sketchA", "paper.sketchB", "paper.attackA", "paper.attackB"):
        script[role] *= 2
    false_verdict = {"verdict": "FALSE", "outline": [], "gaps": [], "refs": [], "reason": "claimed counterexample"}
    script["redteam"] = [{"stdout": false_verdict}, *script["redteam"]]
    runner = make_runner(tmp_path, script)
    assert runner.run() == {"P1": ProblemOutcome.SOLVED}  # FALSE did not kill the root

    run_dir = runner.cfg.run_dir
    _, state = EventStore(run_dir).replay(verify_disk_ssd=True)
    assert [f.kind.value for f in state.failures["P1"]] == ["FALSE"]
    second_sketch = [c for c in ArchiveStore(run_dir).read_call_logs() if c.role == RoleKind.PAPER_SKETCH_A][1]
    assert "claimed counterexample" in (run_dir / second_sketch.instruction.prompt_path).read_text()
