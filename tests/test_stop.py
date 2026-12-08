"""§8 stop conditions over the ledger (stop.py)."""

from __future__ import annotations

from datetime import UTC, datetime, timedelta

from harness.core.config import StopConditions
from harness.core.hashing import sha256_text
from harness.core.schemas import (
    Blueprint,
    BlueprintNode,
    CallExit,
    CallLog,
    EventKind,
    EventRecord,
    InputLayer,
    InstructionRef,
    NodeStatus,
    OutputRef,
    ProblemOutcome,
    RoleKind,
    RootKind,
    TokenUsage,
)
from harness.memory.ssd import SSDState
from harness.stop import (
    RUN,
    cycles_without_progress,
    evaluate,
    spent_tokens,
    token_totals,
)

T0 = datetime(2026, 12, 9, tzinfo=UTC)


def node(nid: str, parent: str | None = None, skeleton: str | None = None) -> BlueprintNode:
    stmt = f"theorem {nid.replace('.', '_')} : True := sorry"
    return BlueprintNode(id=nid, parent=parent, children=[], status=NodeStatus.OPEN, informal="",
                         lean_stmt=stmt, lean_stmt_sha=sha256_text(stmt), split_check=None, depth=0,
                         visits=0, attempts=0, created_cycle=0,
                         root_kind=RootKind.TARGET if parent is None else None, skeleton=skeleton)


BP = Blueprint(pid="P1", target_root_id="P1.root", target_sha="x", negation_root_id=None, negation_sha=None,
               outcome=ProblemOutcome.IN_PROGRESS,
               nodes={"P1.root": node("P1.root", skeleton="s"), "P1.n1": node("P1.n1", "P1.root", "s"),
                      "P1.n2": node("P1.n2", "P1.n1")})
STATE = SSDState(blueprints={"P1": BP})


def ev(cycle: int, nid: str | None = None, event: EventKind = EventKind.PAPER_VERDICT, pid: str = "P1",
       ts: datetime = T0, **detail) -> EventRecord:
    return EventRecord(seq=0, ts=ts.isoformat(), cycle=cycle, pid=pid, node=nid, event=event, detail=detail,
                       prev_hash="h", ssd_hash="h", event_hash="h")


def call(pid: str, inp: int | None, out: int | None, cached: int | None = None) -> CallLog:
    source = None if inp is None and out is None and cached is None else "cli_reported"
    return CallLog(call_id="c1", run_id="r", harness_sha="h", cycle=1, pid=pid, node="n",
                   role=RoleKind.SCHEDULER, pool="p", model="m", model_params={}, started_at="t", ended_at="t",
                   duration_s=0.0, tokens=TokenUsage(inp, cached, out, None, source),
                   instruction=InstructionRef("t", "s", "s", "p"), input_layer=InputLayer.DRAM, input_sha="s",
                   output=OutputRef("p", "s", True), exit=CallExit.OK)


def test_spent_tokens_excludes_cache_reads_and_unreported() -> None:
    assert spent_tokens(TokenUsage(10, 5000, 3, 2, "cli_reported")) == 13
    assert spent_tokens(TokenUsage(None, None, None, None, None)) == 0
    assert token_totals([call("P1", 10, 5), call("*", 100, 0), call("P2", None, None)]) == (115, {"P1": 15, "P2": 0})


def test_leaf_proofs_are_not_progress_but_assembly_is() -> None:
    records = [ev(0, event=EventKind.PROBLEM_INIT), ev(1, "P1.root"), ev(2, "P1.n2"),
               ev(3, "P1.n2", EventKind.GATE, result="PASS", source="gate"),  # leaf: not progress
               ev(3, "P1.n1", EventKind.GATE, result="PASS", source="assembly"),  # closes upward
               ev(4, "P1.root"), ev(5, "P1.root"), ev(5, "P1.root"),
               ev(6, "P2.root", pid="P2")]  # other problem's cycle does not count
    assert cycles_without_progress(records[:4], BP) == 3
    assert cycles_without_progress(records, BP) == 2


def test_root_gate_pass_is_progress() -> None:
    records = [ev(1, "P1.root"), ev(2, "P1.root", EventKind.GATE, result="PASS", source="gate")]
    assert cycles_without_progress(records, BP) == 0


def test_evaluate_problem_and_run_scopes() -> None:
    records = [ev(0, event=EventKind.PROBLEM_INIT), *(ev(c, "P1.root") for c in range(1, 6))]
    stop = StopConditions(max_no_progress_cycles=5, max_total_budget_tokens=1000, max_wall_clock_seconds=3600)
    decisions = evaluate(state=STATE, records=records, calls=[call("*", 900, 100)], stop=stop,
                         open_pids=["P1"], now=T0 + timedelta(hours=2))
    assert [d.scope for d in decisions] == [RUN, RUN, "P1"]
    assert "run token budget" in decisions[0].reason and "wall clock 7200s" in decisions[1].reason


def test_unset_caps_never_stop() -> None:
    records = [ev(c, "P1.root") for c in range(500)]
    assert evaluate(state=STATE, records=records, calls=[call("P1", 10**9, 0)], stop=StopConditions(),
                    open_pids=["P1"], now=T0 + timedelta(days=30)) == []


def test_example_config_matches_documented_defaults() -> None:
    from pathlib import Path

    sc = StopConditions.load(Path(__file__).parents[1] / "configs" / "stop_conditions.example.json")
    assert (sc.max_lean_attempts, sc.max_gap_loops, sc.max_no_progress_cycles) == (12, 5, 30)
    assert (sc.max_problem_budget_tokens, sc.max_total_budget_tokens) == (30_000_000, 120_000_000)
    assert sc.max_wall_clock_seconds == 72 * 3600
