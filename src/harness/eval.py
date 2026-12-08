"""Post-run evaluation (§7.4) computed solely from logs/{events,calls,violations}.jsonl."""

from __future__ import annotations

from collections import Counter
from pathlib import Path
from typing import Any

from harness.core.schemas import CallExit, CallLog, EventKind, RoleKind
from harness.memory.archive import ArchiveStore
from harness.memory.events import EventStore

STAGES = ("scheduler", "paper", "redteam", "lean")

_ROLE_TO_STAGE = {
    RoleKind.SCHEDULER: "scheduler",
    RoleKind.PAPER_SKETCH_A: "paper",
    RoleKind.PAPER_SKETCH_B: "paper",
    RoleKind.PAPER_ATTACK_A: "paper",
    RoleKind.PAPER_ATTACK_B: "paper",
    RoleKind.REDTEAM: "redteam",
    RoleKind.LEAN: "lean",
}


def _aggregate_tokens(calls: list[CallLog]) -> dict[str, int]:
    totals = {"input": 0, "cached_input": 0, "output": 0, "reasoning": 0, "unreported_calls": 0}
    for call in calls:
        if call.tokens.source == "cli_reported":
            totals["input"] += call.tokens.input or 0
            totals["cached_input"] += call.tokens.cached_input or 0
            totals["output"] += call.tokens.output or 0
            totals["reasoning"] += call.tokens.reasoning or 0
        else:
            totals["unreported_calls"] += 1
    return totals


def evaluate_run(run_dir: Path) -> dict[str, Any]:
    """Compute a deterministic, JSON-serializable evaluation report from logs/ only."""
    records, state = EventStore(run_dir).replay(verify_disk_ssd=False)
    archive = ArchiveStore(run_dir)
    calls = archive.read_call_logs()
    violations = archive.read_violations()

    # Problems
    calls_by_pid: dict[str, list[CallLog]] = {pid: [] for pid in state.blueprints}
    for call in calls:
        if call.pid != "*":
            calls_by_pid.setdefault(call.pid, []).append(call)

    problems: dict[str, Any] = {}
    for pid in sorted(calls_by_pid):
        pcalls = calls_by_pid[pid]
        bp = state.blueprints.get(pid)
        problems[pid] = {
            "outcome": bp.outcome.value if bp is not None else "UNKNOWN",
            "calls": len(pcalls),
            "duration_s": round(sum(c.duration_s for c in pcalls), 6),
            "tokens": _aggregate_tokens(pcalls),
        }

    # Stages
    calls_by_stage: dict[str, list[CallLog]] = {s: [] for s in STAGES}
    for call in calls:
        calls_by_stage[_ROLE_TO_STAGE[call.role]].append(call)

    stages = {
        stage: {
            "calls": len(scalls),
            "duration_s": round(sum(c.duration_s for c in scalls), 6),
            "tokens": _aggregate_tokens(scalls),
        }
        for stage, scalls in calls_by_stage.items()
    }

    # Events: paper verdicts, split assembly, gate
    paper_verdicts = {"PASS": 0, "GAP": 0, "FALSE": 0}
    split_checks = 0
    split_passed = 0
    attempts_per_leaf: Counter[str] = Counter()
    gate_results = {"PASS": 0, "FAIL": 0, "VIOLATION": 0}
    fail_by_source: Counter[str] = Counter()

    for rec in records:
        if rec.event == EventKind.PAPER_VERDICT:
            v = rec.detail.get("verdict")
            if v in paper_verdicts:
                paper_verdicts[v] += 1
        elif rec.event == EventKind.SPLIT_CHECK:
            split_checks += 1
            if rec.detail.get("result") == "PASS":
                split_passed += 1
        elif rec.event == EventKind.GATE:
            res = rec.detail.get("result")
            if res in gate_results:
                gate_results[res] += 1
            source = str(rec.detail.get("source") or "unknown")
            if source != "assembly" and rec.node is not None:
                attempts_per_leaf[rec.node] += 1
            if res != "PASS":
                fail_by_source[source] += 1

    # Violations (join model via call_id → calls.jsonl)
    model_by_call = {c.call_id: c.model for c in calls}
    v_by_role: Counter[str] = Counter()
    v_by_model: Counter[str] = Counter()
    v_by_kind: Counter[str] = Counter()
    for v in violations:
        v_by_role[v.role] += 1
        model = model_by_call.get(v.call_id, "runner") if v.call_id is not None else "runner"
        v_by_model[model] += 1
        v_by_kind[v.kind.value] += 1

    # Pools
    calls_by_pool: dict[str, list[CallLog]] = {}
    for call in calls:
        calls_by_pool.setdefault(call.pool, []).append(call)

    pools: dict[str, Any] = {}
    for pool in sorted(calls_by_pool):
        pcalls = calls_by_pool[pool]
        ok = sum(1 for c in pcalls if c.exit == CallExit.OK)
        pools[pool] = {
            "calls": len(pcalls),
            "ok": ok,
            "success_rate": ok / len(pcalls),
        }

    return {
        "problems": problems,
        "tokens": _aggregate_tokens(calls),
        "stages": stages,
        "paper_verdicts": paper_verdicts,
        "assembly": {
            "checks": split_checks,
            "passed": split_passed,
            "pass_rate": (split_passed / split_checks) if split_checks else None,
        },
        "gate": {
            "attempts_per_leaf": dict(sorted(attempts_per_leaf.items())),
            "results": gate_results,
            "fail_by_source": dict(sorted(fail_by_source.items())),
        },
        "violations": {
            "total": len(violations),
            "by_role": dict(sorted(v_by_role.items())),
            "by_model": dict(sorted(v_by_model.items())),
            "by_kind": dict(sorted(v_by_kind.items())),
        },
        "pools": pools,
    }


def render_markdown(report: dict[str, Any]) -> str:
    """Render an evaluation report dict as a concise Markdown summary."""
    lines: list[str] = ["# Harness v2.0 Run Evaluation", ""]

    # Problems
    lines.append("## Problems")
    lines.append("")
    lines.append("| Problem | Outcome | Calls | Duration (s) | Input Tok | Output Tok | Unreported |")
    lines.append("|---|---|---:|---:|---:|---:|---:|")
    for pid, p in report["problems"].items():
        t = p["tokens"]
        lines.append(
            f"| {pid} | {p['outcome']} | {p['calls']} | {p['duration_s']:.2f} "
            f"| {t['input']} | {t['output']} | {t['unreported_calls']} |"
        )
    lines.append("")

    # Totals
    rt = report["tokens"]
    lines.append("## Total Tokens")
    lines.append("")
    lines.append(
        f"- input: {rt['input']}, cached_input: {rt['cached_input']}, "
        f"output: {rt['output']}, reasoning: {rt['reasoning']}, "
        f"unreported_calls: {rt['unreported_calls']}"
    )
    lines.append("")

    # Stages
    lines.append("## Stages")
    lines.append("")
    lines.append("| Stage | Calls | Duration (s) | Input Tok | Output Tok | Unreported |")
    lines.append("|---|---:|---:|---:|---:|---:|")
    for stage, s in report["stages"].items():
        t = s["tokens"]
        lines.append(
            f"| {stage} | {s['calls']} | {s['duration_s']:.2f} "
            f"| {t['input']} | {t['output']} | {t['unreported_calls']} |"
        )
    lines.append("")

    # Paper, Assembly, Gate
    pv = report["paper_verdicts"]
    asm = report["assembly"]
    gate = report["gate"]
    pass_rate = f"{asm['pass_rate']:.1%}" if asm["pass_rate"] is not None else "n/a"
    lines.append("## Paper, Assembly & Gate")
    lines.append("")
    lines.append(f"- Paper verdicts: PASS={pv['PASS']}, GAP={pv['GAP']}, FALSE={pv['FALSE']}")
    lines.append(f"- Split assembly: {asm['passed']}/{asm['checks']} ({pass_rate})")
    lines.append(
        f"- Gate results: PASS={gate['results']['PASS']}, "
        f"FAIL={gate['results']['FAIL']}, VIOLATION={gate['results']['VIOLATION']}"
    )
    if gate["fail_by_source"]:
        src_str = ", ".join(f"{k}={v}" for k, v in gate["fail_by_source"].items())
        lines.append(f"- Gate non-PASS by source: {src_str}")
    lines.append("")

    # Pools
    lines.append("## Pools")
    lines.append("")
    lines.append("| Pool | Calls | OK | Success Rate |")
    lines.append("|---|---:|---:|---:|")
    for pool, p in report["pools"].items():
        lines.append(f"| {pool} | {p['calls']} | {p['ok']} | {p['success_rate']:.1%} |")
    lines.append("")

    # Violations
    v = report["violations"]
    lines.append("## Violations")
    lines.append("")
    lines.append(f"- Total: {v['total']}")
    if v["by_role"]:
        lines.append("- By role: " + ", ".join(f"{k}={n}" for k, n in v["by_role"].items()))
    if v["by_model"]:
        lines.append("- By model: " + ", ".join(f"{k}={n}" for k, n in v["by_model"].items()))
    if v["by_kind"]:
        lines.append("- By kind: " + ", ".join(f"{k}={n}" for k, n in v["by_kind"].items()))
    lines.append("")

    return "\n".join(lines)
