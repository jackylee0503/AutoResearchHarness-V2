"""Walking skeleton: ① runner → ② scheduler → ③ paper → ④ sprint → gate, with mock agents and the
fake gate. Zero paid calls. Covers SOLVED, retry with gate errors fed back, write-scope violation
→ BLOCKED → FAILED, schema violation, and crash-resume from events.jsonl.
"""

from __future__ import annotations

import json
import shutil
import sys
from pathlib import Path

import pytest

import harness.testing.fake_gate as fake_gate_module
from harness.core.config import StopConditions
from harness.core.schemas import CallExit, ProblemOutcome, RoleKind, ViolationKind
from harness.dag.lean_check import FakeLeanChecker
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


def make_runner(tmp: Path, script: dict, *, checker=None, problems: dict | None = None,
                **cfg_overrides) -> Runner:
    run_dir = tmp / "runs" / "r01"
    if not (run_dir / "problems").exists():
        if problems is None:
            shutil.copytree(FIXTURES / "problems", run_dir / "problems")
        else:
            for rel, content in problems.items():
                (run_dir / "problems" / rel).parent.mkdir(parents=True, exist_ok=True)
                (run_dir / "problems" / rel).write_text(content, encoding="utf-8")
    lean_proj = tmp / "lean_proj"
    (lean_proj / "Library").mkdir(parents=True, exist_ok=True)
    (lean_proj / "Library" / "Locked.lean").write_text("-- locked library\n", encoding="utf-8")

    pools = json.loads((FIXTURES / "pools.json").read_text(encoding="utf-8"))
    (tmp / "script.json").write_text(json.dumps(script), encoding="utf-8")
    for spec in pools["pools"].values():
        spec["script"] = "script.json"
    (tmp / "pools.json").write_text(json.dumps(pools), encoding="utf-8")

    stop_kw = {k: cfg_overrides.pop(k) for k in list(cfg_overrides) if k in StopConditions.__dataclass_fields__}
    cfg = RunnerConfig(run_id="r01", run_dir=run_dir, lean_proj=lean_proj, prompts_dir=PROMPTS,
                       harness_sha="test", stop=StopConditions(**stop_kw), **cfg_overrides)
    gate = GateClient([sys.executable, fake_gate_module.__file__])
    return Runner(cfg, load_router(tmp / "pools.json"), gate, checker or FakeLeanChecker())


def roles_called(run_dir: Path) -> list[str]:
    return [c.role.value for c in ArchiveStore(run_dir).read_call_logs()]


def test_single_cycle_reaches_solved(tmp_path: Path) -> None:
    runner = make_runner(tmp_path, base_script())
    assert runner.run() == {"P1": ProblemOutcome.SOLVED}

    run_dir = runner.cfg.run_dir
    called = roles_called(run_dir)
    assert called[0] == "scheduler"
    assert set(called[1:3]) == {"paper.sketchA", "paper.sketchB"}
    assert called[3:] == ["redteam", "lean"]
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


SPLIT_PREAMBLE = "-- problem P1\nopen Nat\n\n"
SPLIT_TARGET = SPLIT_PREAMBLE + "theorem target (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := sorry\n"


def split_script() -> dict:
    def paper(n: int) -> dict:
        return {"paper.sketchA": ["sketch A"] * n, "paper.sketchB": ["sketch B"] * n,
                "paper.attackA": ["attack A"] * n, "paper.attackB": ["attack B"] * n}

    def passed(ref: str) -> dict:
        return {"stdout": {"verdict": "PASS", "outline": [f"apply {ref}"], "gaps": [], "refs": []}}

    return {
        "scheduler": [
            {"stdout": {"action": "PAPER", "pid": "P1", "node": "P1.root"}},
            {"stdout": {"action": "SPLIT", "pid": "P1", "node": "P1.root",
                        "parent_proof_skeleton": "fun hp => step2 q r hqr (step1 p q hpq hp)",
                        "children": [
                            {"informal": "first hop",
                             "lean_stmt": "theorem step1 (p q : Prop) (h : p → q) : p → q := sorry"},
                            {"informal": "second hop",
                             "lean_stmt": "theorem step2 (q r : Prop) (h : q → r) : q → r := sorry"}]}},
            {"stdout": {"action": "PAPER", "pid": "P1", "node": "P1.n1"}},
            {"stdout": {"action": "PAPER", "pid": "P1", "node": "P1.n2"}},
        ],
        **paper(3),
        "redteam": [
            {"stdout": {"verdict": "GAP", "outline": [], "gaps": ["go through q"], "refs": []}},
            passed("h"), passed("h"),
        ],
        "lean": [
            {"writes": {"Work/P1.n1/Attempt.lean":
                        SPLIT_PREAMBLE + "theorem step1 (p q : Prop) (h : p → q) : p → q := h\n"}},
            {"writes": {"Work/P1.n2/Attempt.lean":
                        SPLIT_PREAMBLE + "theorem step2 (q r : Prop) (h : q → r) : q → r := h\n"}},
        ],
    }


def _run_split_scenario(tmp_path: Path, checker=None) -> Runner:
    runner = make_runner(tmp_path, split_script(), checker=checker,
                         problems={"P1/Target.lean": SPLIT_TARGET, "P1/informal.md": "p→q→r chains"})
    assert runner.run() == {"P1": ProblemOutcome.SOLVED}
    return runner


def test_split_then_prove_children_then_assemble_root(tmp_path: Path) -> None:
    runner = _run_split_scenario(tmp_path)
    run_dir = runner.cfg.run_dir
    records, state = EventStore(run_dir).replay(verify_disk_ssd=True)
    events = [(r.cycle, r.node, r.event.value, r.detail.get("result") or r.detail.get("verdict")) for r in records]
    assert (2, "P1.root", "split_check", "PASS") in events
    assert events[-1] == (4, "P1.root", "gate", "PASS")  # root proved by assembly, same cycle as last leaf
    nodes = state.blueprints["P1"].nodes
    assert {n: nodes[n].status.value for n in ("P1.root", "P1.n1", "P1.n2")} == dict.fromkeys(
        ("P1.root", "P1.n1", "P1.n2"), "PROVED")
    root_proof = (run_dir / "ssd" / "results" / "P1" / "P1.root.lean").read_text()
    assert root_proof.count("open Nat") == 1 and "theorem step1" in root_proof and "sorry" not in root_proof

    lean_prompt = (run_dir / ArchiveStore(run_dir).read_call_logs()[-1].instruction.prompt_path).read_text()
    assert "open Nat" in lean_prompt  # child Register carries the problem preamble
    assert ArchiveStore(run_dir).read_violations() == []


def test_roots_are_gated_by_verify_root_and_leaves_by_verify_leaf(tmp_path: Path) -> None:
    # verify-leaf never runs NonVacuity.lean, so a root gated through it left `non_vacuity`
    # null in every gate record (got-batch2/3/3b). Roots must go through verify-root.
    runner = _run_split_scenario(tmp_path)
    records, _ = EventStore(runner.cfg.run_dir).replay(verify_disk_ssd=True)
    gates = {r.node: r.detail["checks"] for r in records if r.event.value == "gate"}
    assert "non_vacuity" in gates["P1.root"]
    assert all("non_vacuity" not in gates[n] for n in ("P1.n1", "P1.n2"))

    nv = runner.cfg.run_dir / "problems" / "P1" / "NonVacuity.lean"
    assert gates["P1.root"]["non_vacuity"] is nv.is_file()


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean toolchain not installed")
def test_split_scenario_with_real_lean_assembly_check(tmp_path: Path) -> None:
    from harness.dag.lean_check import LeanFileChecker

    _run_split_scenario(tmp_path, checker=LeanFileChecker(tmp_path / "lean_proj"))


def test_rejected_split_is_recorded_and_blocks_after_cap(tmp_path: Path) -> None:
    script = split_script()
    bad_split = json.loads(json.dumps(script["scheduler"][1]))
    bad_split["stdout"]["parent_proof_skeleton"] = "FAKE_ERROR"
    script["scheduler"] = [script["scheduler"][0], bad_split, bad_split]
    runner = make_runner(tmp_path, script, max_gap_loops=2,
                         problems={"P1/Target.lean": SPLIT_TARGET})
    assert runner.run() == {"P1": ProblemOutcome.FAILED}

    _, state = EventStore(runner.cfg.run_dir).replay(verify_disk_ssd=True)
    assert [f.kind.value for f in state.failures["P1"]] == ["SPLIT_REJECTED", "SPLIT_REJECTED", "BLOCKED"]
    assert "assembly check failed" in state.failures["P1"][0].reason
    assert state.blueprints["P1"].nodes["P1.root"].status.value == "BLOCKED"


def test_tampered_target_aborts_on_resume(tmp_path: Path) -> None:
    from harness.runner import TreeInvariantError

    runner = make_runner(tmp_path, base_script())
    runner._init_problems()  # run started, then someone edits the locked target
    (runner.cfg.run_dir / "problems" / "P1" / "Target.lean").write_text("theorem target : True := sorry\n")
    with pytest.raises(TreeInvariantError, match="locked"):
        make_runner(tmp_path, base_script()).run()


def test_negation_proved_gives_disproved(tmp_path: Path) -> None:
    neg_proof = "theorem not_target : ¬ (∀ n : Nat, n + 1 = n) := fun h => Nat.succ_ne_self 0 (h 0)\n"
    script = base_script()
    script["scheduler"] = [{"stdout": {"action": "PAPER", "pid": "P1", "node": "P1.neg"}}]
    script["lean"] = [{"writes": {"Work/P1.neg/Attempt.lean": neg_proof}}]
    runner = make_runner(tmp_path, script, problems={
        "P1/Target.lean": "theorem target : ∀ n : Nat, n + 1 = n := sorry\n",
        "P1/Negation.lean": "theorem not_target : ¬ (∀ n : Nat, n + 1 = n) := sorry\n",
    })
    assert runner.run() == {"P1": ProblemOutcome.DISPROVED}
    _, state = EventStore(runner.cfg.run_dir).replay(verify_disk_ssd=True)
    assert state.blueprints["P1"].nodes["P1.root"].status.value == "OPEN"  # target untouched


def test_no_progress_stop_closes_split_problem_as_partial(tmp_path: Path) -> None:
    """Leaf n1 proves, n2 keeps failing: proving leaves is not progress (§5.6 p.5), so the
    no-progress cap closes the problem, and the proved leaf in the live tree makes it PARTIAL."""
    script = split_script()
    script["lean"] = [script["lean"][0], {"writes": {"Work/P1.n2/Attempt.lean": "sorry"}}]
    runner = make_runner(tmp_path, script, max_no_progress_cycles=4,
                         problems={"P1/Target.lean": SPLIT_TARGET})
    assert runner.run() == {"P1": ProblemOutcome.PARTIAL}

    records, state = EventStore(runner.cfg.run_dir).replay(verify_disk_ssd=True)
    assert records[-1].event.value == "stop_check" and records[-1].cycle == 4
    assert "no upward progress for 4 cycles" in records[-1].detail["reason"]
    assert state.blueprints["P1"].nodes["P1.n1"].status.value == "PROVED"


def test_problem_token_budget_stops_after_the_cycle(tmp_path: Path) -> None:
    script = base_script()
    script["paper.sketchA"] = [{"stdout": "sketch", "tokens": {"input": 400, "cached_input": 9000, "output": 200}}]
    script["lean"] = [{"writes": {ATTEMPT: "theorem target (a b : Nat) : a + b = b + a := sorry\n"}}]
    runner = make_runner(tmp_path, script, max_problem_budget_tokens=500)
    assert runner.run() == {"P1": ProblemOutcome.FAILED}
    records, _ = EventStore(runner.cfg.run_dir).replay()
    assert records[-1].cycle == 1 and "problem token budget spent (600 >= 500)" in records[-1].detail["reason"]


class _RacingGate:
    """Delegates to the fake gate, then overwrites the attempt as a concurrent run's rollback would."""

    def __init__(self, inner: GateClient, lean_proj: Path) -> None:
        self.inner, self.lean_proj, self.raced = inner, lean_proj, False

    def __getattr__(self, name: str):
        return getattr(self.inner, name)

    def verify_root(self, **kw):
        v = self.inner.verify_root(**kw)
        if not self.raced:
            self.raced = True
            (self.lean_proj / kw["attempt"]).write_text("-- stale draft\n", encoding="utf-8")
        return v


def test_attempt_changed_during_gate_discards_pass_and_stores_judged_bytes(tmp_path: Path) -> None:
    script = base_script()
    script["lean"] = script["lean"] * 2
    runner = make_runner(tmp_path, script)
    runner.gate = _RacingGate(runner.gate, runner.cfg.lean_proj)
    assert runner.run() == {"P1": ProblemOutcome.SOLVED}

    records, _ = EventStore(runner.cfg.run_dir).replay(verify_disk_ssd=True)
    gates = [r for r in records if r.event.value == "gate"]
    assert gates[0].detail["result"] == "FAIL"
    assert any("changed while the gate ran" in e for e in gates[0].detail["errors"])
    assert "result_sha" not in gates[0].detail
    assert gates[-1].detail["result"] == "PASS"
    stored = (runner.cfg.run_dir / "ssd" / "results" / "P1" / "P1.root.lean").read_text()
    assert stored == GOOD_PROOF


def test_lean_proj_run_lock_refuses_a_second_run(tmp_path: Path) -> None:
    from harness.dag.workspace import LeanProjBusyError, lean_proj_run_lock

    with (lean_proj_run_lock(tmp_path, holder="run_id=a"),
          pytest.raises(LeanProjBusyError, match="run_id=a"),
          lean_proj_run_lock(tmp_path, holder="run_id=b")):
        pass
    with lean_proj_run_lock(tmp_path, holder="run_id=b"):
        pass  # released after the first run exits


def test_empty_attempt_skips_gate_and_says_so(tmp_path: Path) -> None:
    script = base_script()
    script["lean"] = [{"stdout": "I did not write anything"}, {"writes": {ATTEMPT: GOOD_PROOF}}]
    runner = make_runner(tmp_path, script)
    assert runner.run() == {"P1": ProblemOutcome.SOLVED}

    run_dir = runner.cfg.run_dir
    records, _ = EventStore(run_dir).replay(verify_disk_ssd=True)
    gates = [r.detail for r in records if r.event.value == "gate"]
    assert gates[0]["result"] == "FAIL" and gates[0]["source"] == "workspace"
    assert "Attempt.lean is empty" in gates[0]["errors"][0]
    second_lean = ArchiveStore(run_dir).read_call_logs()[-1]
    assert "Attempt.lean is empty" in (run_dir / second_lean.instruction.prompt_path).read_text()


def test_prover_split_request_reopens_node_for_the_scheduler(tmp_path: Path) -> None:
    script = split_script()
    script["redteam"] = [passed for passed in script["redteam"][1:]]
    script["redteam"].insert(0, {"stdout": {"verdict": "PASS", "outline": ["chain the hops"], "gaps": [],
                                           "refs": []}})
    script["lean"].insert(0, {"stdout": 'Too large for one attempt.\nSPLIT_REQUEST: ["first hop", "second hop"]'})
    runner = make_runner(tmp_path, script,
                         problems={"P1/Target.lean": SPLIT_TARGET, "P1/informal.md": "p→q→r chains"})
    assert runner.run() == {"P1": ProblemOutcome.SOLVED}

    run_dir = runner.cfg.run_dir
    records, state = EventStore(run_dir).replay(verify_disk_ssd=True)
    events = [(r.cycle, r.node, r.event.value, r.detail.get("result") or r.detail.get("verdict"),
               r.detail.get("source")) for r in records]
    assert (1, "P1.root", "paper_verdict", "GAP", "prover") in events
    assert not any(e[1] == "P1.root" and e[2] == "gate" and e[0] == 1 for e in events)  # no gate on the empty file
    assert (2, "P1.root", "split_check", "PASS", None) in events
    assert state.blueprints["P1"].nodes["P1.root"].attempts == 1  # only the assembled proof was gated


def test_parse_split_request_variants() -> None:
    from harness.runner_proving import parse_split_request

    assert parse_split_request('x\nSPLIT_REQUEST: ["a", " b "]\n') == ["a", "b"]
    assert parse_split_request("SPLIT_REQUEST: split along the outline") == ["split along the outline"]
    assert parse_split_request("no request here") is None
    assert parse_split_request(None) is None
    assert parse_split_request("SPLIT_REQUEST: []") is None
