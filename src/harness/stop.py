"""§8 stop conditions that need the whole ledger: token budgets, no-progress, wall clock.

Evaluated only at write-back, after a cycle's ④ (design §8). Node-scope caps (Lean attempts,
rejected splits, depth, node count) are enforced where they happen, in the runner.

Pure functions over the event log and call log, so `harness replay` / eval can recompute every
decision after the run.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime

from harness.core.config import StopConditions
from harness.core.schemas import Blueprint, CallLog, EventKind, EventRecord, TokenUsage
from harness.memory.ssd import SSDState

RUN = "run"


@dataclass(frozen=True)
class StopDecision:
    scope: str  # "run" or a pid
    reason: str


def spent_tokens(tokens: TokenUsage) -> int:
    """Billable tokens of one call: fresh input + output. Cache reads are excluded (they dominate
    raw counts on cached CLIs yet cost a fraction), and reasoning is already inside output for
    the CLIs that report it. Calls whose CLI reports nothing count 0: no estimates (§7.1)."""
    return (tokens.input or 0) + (tokens.output or 0)


def token_totals(calls: list[CallLog]) -> tuple[int, dict[str, int]]:
    """(run total, per problem). Scheduler calls (pid "*") count only toward the run total."""
    per_pid: dict[str, int] = {}
    total = 0
    for call in calls:
        n = spent_tokens(call.tokens)
        total += n
        if call.pid != "*":
            per_pid[call.pid] = per_pid.get(call.pid, 0) + n
    return total, per_pid


def is_progress(rec: EventRecord, bp: Blueprint) -> bool:
    """Progress closes something upward (§5.6 principle 5): a root proved, or a split node proved
    by assembly. Proving leaves alone keeps a problem busy but is not progress."""
    if rec.event != EventKind.GATE or rec.detail.get("result") != "PASS" or rec.node is None:
        return False
    node = bp.nodes.get(rec.node)
    return rec.detail.get("source") == "assembly" or (node is not None and node.parent is None)


def cycles_without_progress(records: list[EventRecord], bp: Blueprint) -> int:
    """Cycles that worked on this problem since its last progress (or since it started). Counting
    only this problem's cycles keeps the cap meaningful when several problems share the loop."""
    worked: set[int] = set()
    for rec in records:
        if rec.pid != bp.pid or rec.cycle == 0:
            continue
        if is_progress(rec, bp):
            worked.clear()
        else:
            worked.add(rec.cycle)
    return len(worked)


def evaluate(*, state: SSDState, records: list[EventRecord], calls: list[CallLog],
             stop: StopConditions, open_pids: list[str], now: datetime) -> list[StopDecision]:
    decisions: list[StopDecision] = []
    total, per_pid = token_totals(calls)
    if stop.max_total_budget_tokens is not None and total >= stop.max_total_budget_tokens:
        decisions.append(StopDecision(RUN, f"run token budget spent ({total} >= {stop.max_total_budget_tokens})"))
    if stop.max_wall_clock_seconds is not None and records:
        elapsed = (now - datetime.fromisoformat(records[0].ts)).total_seconds()
        if elapsed >= stop.max_wall_clock_seconds:
            decisions.append(StopDecision(RUN, f"wall clock {int(elapsed)}s >= {stop.max_wall_clock_seconds}s"))
    for pid in open_pids:
        spent = per_pid.get(pid, 0)
        if stop.max_problem_budget_tokens is not None and spent >= stop.max_problem_budget_tokens:
            decisions.append(StopDecision(pid, f"problem token budget spent ({spent} >= "
                                               f"{stop.max_problem_budget_tokens})"))
            continue
        idle = cycles_without_progress(records, state.blueprints[pid])
        if stop.max_no_progress_cycles is not None and idle >= stop.max_no_progress_cycles:
            decisions.append(StopDecision(pid, f"no upward progress for {idle} cycles"))
    return decisions
