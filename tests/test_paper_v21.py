"""Tests for Harness v2.1 Paper session & runner improvements:
- Lean definition context extraction (0-hop + 1-hop)
- Parallel sketchA || sketchB with 2-pool graceful degradation
- In-session 1-shot REVISE loop (REVISE -> paper_revise -> PASS, and REVISE x2 -> GAP)
- Stage-1 sketch checkpointing across transient redteam failures
- Simple-leaf Lean fast-track (skip Paper on short deep leaves; fall back to Paper on failure)
- Gemini/agy silent empty SUCCESS -> RATE_LIMITED
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from test_e2e_mock_cycle import ATTEMPT, GOOD_PROOF, base_script, make_runner

from harness.core.proc import ProcessResult
from harness.core.schemas import (
    BlueprintNode,
    CallExit,
    EventKind,
    NodeStatus,
    PaperVerdict,
    ProblemOutcome,
    RoleKind,
    SchedulerAction,
    TaskPacket,
)
from harness.dag.lean_context import extract_lean_context
from harness.memory.archive import ArchiveStore
from harness.memory.events import EventStore
from harness.pools.adapters.gemini import parse_result as parse_gemini
from harness.pools.router import NoPoolAvailable
from harness.roles.paper import run_paper_session


def test_extract_lean_context_pulls_direct_and_one_hop_defs(tmp_path: Path) -> None:
    lib = tmp_path / "Library" / "Demo"
    lib.mkdir(parents=True)
    (lib / "Base.lean").write_text(
        "structure CorePayoff where\n"
        "  val : Nat\n"
        "  nonneg : 0 <= val\n\n"
        "def unusedHelper : Nat := 42\n",
        encoding="utf-8",
    )
    (lib / "Game.lean").write_text(
        "import Library.Demo.Base\n\n"
        "structure MyGame where\n"
        "  payoff : CorePayoff\n"
        "  pos : 0 < payoff.val\n\n"
        "theorem someLongProof : True := by\n"
        "  trivial\n",
        encoding="utf-8",
    )
    stmt = "import Library.Demo.Game\nlemma check (G : MyGame) : 0 <= G.payoff.val := sorry\n"
    ctx = extract_lean_context(tmp_path, stmt)
    assert "structure MyGame where" in ctx
    assert "structure CorePayoff where" in ctx
    assert "unusedHelper" not in ctx
    assert "someLongProof" not in ctx


def test_gemini_silent_empty_success_maps_to_rate_limited() -> None:
    proc = ProcessResult(
        returncode=0,
        stdout=json.dumps({
            "conversation_id": "abc",
            "status": "SUCCESS",
            "response": "",
            "duration_seconds": 0,
            "num_turns": 1,
            "usage": {"input_tokens": 0, "output_tokens": 0, "total_tokens": 0},
        }),
        stderr="warning: run ended with no output and no recorded error\n",
    )
    res = parse_gemini(proc, default_model="claude-opus-5-5-high")
    assert res.exit_kind == CallExit.RATE_LIMITED


def _make_packet(lean_context: str = "") -> TaskPacket:
    return TaskPacket(
        cycle=1,
        pid="P1",
        node="P1.root",
        action=SchedulerAction.PAPER,
        informal="test",
        lean_stmt="theorem t : True := sorry",
        parent_informal=None,
        failures=[],
        k=5,
        lean_context=lean_context,
    )


def test_paper_revise_loop_resolves_to_pass_and_degrades_on_second_revise(tmp_path: Path) -> None:
    seen: list[tuple[RoleKind, str, dict[str, Any]]] = []
    rt_responses = [
        {"verdict": "REVISE", "outline": ["step 1"], "gaps": ["fix constant c"], "refs": [], "target_sketch": "B"},
        {"verdict": "PASS", "outline": ["step 1 fixed"], "gaps": [], "refs": []},
    ]

    def fake_call(role: RoleKind, template_id: str, _layer: Any, payload: dict[str, Any], parse: Any) -> Any:
        seen.append((role, template_id, payload))
        if role == RoleKind.PAPER_SKETCH_A:
            return parse("sketch A")
        if role == RoleKind.PAPER_SKETCH_B:
            return parse("sketch B revised" if template_id == "paper_revise" else "sketch B")
        return parse(json.dumps(rt_responses.pop(0)))

    ckpt = tmp_path / "ckpt.json"
    out = run_paper_session(fake_call, _make_packet(lean_context="structure S where\n  x : Nat"), checkpoint_path=ckpt)
    assert out.verdict == PaperVerdict.PASS
    assert not ckpt.exists()
    revise_calls = [(r, t, p) for r, t, p in seen if t == "paper_revise"]
    assert len(revise_calls) == 1
    assert revise_calls[0][0] == RoleKind.PAPER_SKETCH_B
    assert revise_calls[0][2]["redteam_critique"] == ["fix constant c"]
    rt_calls = [p for r, _, p in seen if r == RoleKind.REDTEAM]
    assert rt_calls[0]["lean_context"].startswith("structure S")
    assert rt_calls[0]["revision_round"] == 0
    assert rt_calls[1]["revision_round"] == 1

    # Second REVISE degrades to GAP so downstream never sees REVISE
    rt_twice = [
        {"verdict": "REVISE", "outline": ["s"], "gaps": ["g1"], "refs": [], "target_sketch": "A"},
        {"verdict": "REVISE", "outline": ["s"], "gaps": ["still g1"], "refs": [], "target_sketch": "A"},
    ]

    def fake_call_twice(role: RoleKind, template_id: str, _layer: Any, _payload: dict[str, Any], parse: Any) -> Any:
        if role == RoleKind.REDTEAM:
            return parse(json.dumps(rt_twice.pop(0)))
        return parse("sketch")

    out2 = run_paper_session(fake_call_twice, _make_packet())
    assert out2.verdict == PaperVerdict.GAP
    assert out2.gaps == ["still g1"]


def test_paper_graceful_two_pool_degrade_when_second_sketch_has_no_pool(tmp_path: Path) -> None:
    def fake_call(role: RoleKind, _tpl: str, _layer: Any, payload: dict[str, Any], parse: Any) -> Any:
        if role == RoleKind.PAPER_SKETCH_B:
            raise NoPoolAvailable("only 2 pools active", wait_s=30.0)
        if role == RoleKind.PAPER_SKETCH_A:
            return parse("solo sketch A")
        assert len(payload["sketches"]) == 1
        assert payload["sketches"][0]["id"] == "A"
        return parse(json.dumps({"verdict": "PASS", "outline": ["one step"], "gaps": [], "refs": []}))

    out = run_paper_session(fake_call, _make_packet(), checkpoint_path=tmp_path / "ckpt.json")
    assert out.verdict == PaperVerdict.PASS


def test_paper_checkpoint_reuses_sketches_after_redteam_schema_error(tmp_path: Path) -> None:
    script = base_script()
    script["scheduler"] *= 2
    script["redteam"] = [
        {"stdout": {"verdict": "PASS", "outline": [], "gaps": [], "refs": []}},  # invalid schema
        *script["redteam"],
    ]
    runner = make_runner(tmp_path, script)
    assert runner.run() == {"P1": ProblemOutcome.SOLVED}

    calls = ArchiveStore(runner.cfg.run_dir).read_call_logs()
    # Sketches ran ONLY once (cycle 1) and were reused from checkpoint in cycle 2!
    assert sum(1 for c in calls if c.role == RoleKind.PAPER_SKETCH_A) == 1
    assert sum(1 for c in calls if c.role == RoleKind.PAPER_SKETCH_B) == 1
    assert sum(1 for c in calls if c.role == RoleKind.REDTEAM) == 2


def test_simple_leaf_fast_track_skips_paper_on_deep_short_lemma(tmp_path: Path) -> None:
    script = base_script()
    script["scheduler"] = [{"stdout": {"action": "PAPER", "pid": "P1", "node": "P1.n3"}}]
    script["lean"] = [{"writes": {ATTEMPT: GOOD_PROOF}}]
    runner = make_runner(tmp_path, script)
    state = runner._init_problems()

    # Manually inject a depth-3 short leaf node under P1.root to test _is_simple_leaf + fast-track
    bp = state.blueprints["P1"]
    short_leaf = BlueprintNode(
        id="P1.n3",
        parent="P1.root",
        children=[],
        status=NodeStatus.OPEN,
        informal="trivial leaf",
        lean_stmt="theorem target (a b : Nat) : a + b = b + a := sorry",
        lean_stmt_sha=bp.nodes["P1.root"].lean_stmt_sha,
        split_check=None,
        depth=3,
        visits=0,
        attempts=0,
        created_cycle=1,
    )
    assert runner._is_simple_leaf(short_leaf)
    assert not runner._is_simple_leaf(bp.nodes["P1.root"])  # depth 0 root is never fast-tracked

    # Record a SPLIT_CHECK event so P1.n3 exists in the event store
    _, state = runner.events.append(
        cycle=1, pid="P1", node="P1.root", event=EventKind.SPLIT_CHECK,
        detail={"result": "PASS", "skeleton": "by exact target a b", "children": [{
            **short_leaf.to_dict(),
            "lean_stmt": "lemma leaf_comm (a b : Nat) : a + b = b + a := sorry",
            "lean_stmt_sha": "deadbeef" * 8,
        }]},
    )
    # Run _paper on P1.n3 -> should go straight to Lean without calling paper.sketchA/B or redteam
    runner.run_cycle(2, state)
    called = [c.role.value for c in ArchiveStore(runner.cfg.run_dir).read_call_logs()]
    assert "paper.sketchA" not in called
    assert "redteam" not in called
    assert "lean" in called
    records, _ = EventStore(runner.cfg.run_dir).replay()
    assert any(r.event.value == "gate" and r.node == "P1.n3" for r in records)
