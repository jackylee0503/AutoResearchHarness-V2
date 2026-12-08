"""SSD projection from events.jsonl and fresh Scheduler view generation (§5.2, §5.6)."""

from __future__ import annotations

import json
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any

from harness.core.hashing import canonical_sha256
from harness.core.schemas import (
    Blueprint,
    BlueprintNode,
    CacheEntry,
    EventKind,
    EventRecord,
    FailureRecord,
    NodeStatus,
    PaperVerdict,
    ProblemOutcome,
    RootKind,
    SchemaViolationError,
)


class SSDTamperError(ValueError):
    """Raised when on-disk SSD projection disagrees with event-sourced replay."""


@dataclass(frozen=True)
class SSDState:
    """In-memory representation of the SSD projection."""

    blueprints: dict[str, Blueprint] = field(default_factory=dict)
    failures: dict[str, list[FailureRecord]] = field(default_factory=dict)

    def to_canonical_dict(self) -> dict[str, Any]:
        return {
            "blueprints": {
                pid: self.blueprints[pid].to_dict() for pid in sorted(self.blueprints.keys())
            },
            "failures": {
                pid: [f.to_dict() for f in self.failures[pid]]
                for pid in sorted(self.failures.keys())
            },
        }


def ssd_state_hash(state: SSDState) -> str:
    """Deterministic SHA-256 of the entire projected SSD state."""
    return canonical_sha256(state.to_canonical_dict())


def _propagate_proved_upward(bp: Blueprint, proved_node_id: str) -> Blueprint:
    """If all children of a parent are PROVED, keep marking parents PROVED up to root (§3.1)."""
    nodes = dict(bp.nodes)
    cur_id: str | None = proved_node_id
    outcome = bp.outcome

    while cur_id is not None:
        cur = nodes[cur_id]
        if cur.parent is None:
            if cur.status == NodeStatus.PROVED:
                if cur.root_kind == RootKind.TARGET or cur.id == bp.target_root_id:
                    outcome = ProblemOutcome.SOLVED
                elif cur.root_kind == RootKind.NEGATION or cur.id == bp.negation_root_id:
                    outcome = ProblemOutcome.DISPROVED
            break
        parent = nodes[cur.parent]
        if parent.children and all(nodes[cid].status == NodeStatus.PROVED for cid in parent.children):
            nodes[parent.id] = replace(parent, status=NodeStatus.PROVED)
            cur_id = parent.id
        else:
            break

    return replace(bp, nodes=nodes, outcome=outcome)


def apply_event(state: SSDState, event: EventRecord) -> SSDState:
    """Pure projection reducer: apply one EventRecord to SSDState and return new SSDState."""
    blueprints = dict(state.blueprints)
    failures = {pid: list(recs) for pid, recs in state.failures.items()}
    pid = event.pid
    detail = event.detail

    if event.event == EventKind.PROBLEM_INIT:
        if pid in blueprints:
            raise SchemaViolationError(f"problem {pid!r} already initialized", "pid")
        target_node = BlueprintNode.from_dict(detail["target_root"])
        nodes: dict[str, BlueprintNode] = {target_node.id: target_node}
        neg_root_id: str | None = None
        neg_sha: str | None = None
        if detail.get("negation_root") is not None:
            neg_node = BlueprintNode.from_dict(detail["negation_root"])
            nodes[neg_node.id] = neg_node
            neg_root_id = neg_node.id
            neg_sha = neg_node.lean_stmt_sha
        blueprints[pid] = Blueprint(
            pid=pid,
            target_root_id=target_node.id,
            target_sha=target_node.lean_stmt_sha,
            negation_root_id=neg_root_id,
            negation_sha=neg_sha,
            outcome=ProblemOutcome.IN_PROGRESS,
            nodes=nodes,
        )
        failures.setdefault(pid, [])
        return SSDState(blueprints=blueprints, failures=failures)

    if pid not in blueprints:
        raise SchemaViolationError(f"unknown problem {pid!r} for event {event.event.value}", "pid")
    bp = blueprints[pid]

    if event.event == EventKind.SPLIT_CHECK:
        if detail.get("result") == "PASS":
            if event.node is None or event.node not in bp.nodes:
                raise SchemaViolationError(f"unknown parent node {event.node!r}", "node")
            parent = bp.nodes[event.node]
            raw_children = detail.get("children", [])
            if not isinstance(raw_children, list) or not raw_children:
                raise SchemaViolationError("SPLIT_CHECK PASS requires non-empty children", "children")
            nodes = dict(bp.nodes)
            child_ids: list[str] = []
            for raw_child in raw_children:
                child = BlueprintNode.from_dict(raw_child)
                if child.id in nodes:
                    raise SchemaViolationError(f"duplicate child node id {child.id!r}", "children")
                if child.lean_stmt_sha == parent.lean_stmt_sha:
                    raise SchemaViolationError(
                        f"empty split forbidden: child {child.id!r} matches parent sha", "children"
                    )
                nodes[child.id] = child
                child_ids.append(child.id)
            nodes[parent.id] = replace(
                parent,
                status=NodeStatus.SPLIT,
                children=child_ids,
                split_check="PASS",
            )
            blueprints[pid] = replace(bp, nodes=nodes)

    elif event.event == EventKind.PAPER_VERDICT:
        if event.node is None or event.node not in bp.nodes:
            raise SchemaViolationError(f"unknown node {event.node!r}", "node")
        verdict = PaperVerdict(detail["verdict"])
        node = bp.nodes[event.node]
        nodes = dict(bp.nodes)
        updated = replace(node, visits=node.visits + 1)
        if verdict == PaperVerdict.PASS:
            nodes[node.id] = replace(updated, status=NodeStatus.LEAF_READY)
        elif verdict == PaperVerdict.GAP:
            nodes[node.id] = replace(updated, status=NodeStatus.OPEN)
        elif verdict == PaperVerdict.FALSE and node.parent is None:
            # An informal FALSE never refutes a root (§3.1): only Negation.lean passing the gate
            # does. The root stays OPEN; the runner records the claim as a failure.
            nodes[node.id] = replace(updated, status=NodeStatus.OPEN)
        elif verdict == PaperVerdict.FALSE:
            nodes[node.id] = replace(updated, status=NodeStatus.DEAD)
            if node.parent is not None and node.parent in nodes:
                parent = nodes[node.parent]
                for sib_id in parent.children:
                    if sib_id in nodes and nodes[sib_id].status != NodeStatus.PROVED:
                        nodes[sib_id] = replace(nodes[sib_id], status=NodeStatus.DEAD)
                nodes[parent.id] = replace(parent, status=NodeStatus.OPEN, children=[])
        blueprints[pid] = replace(bp, nodes=nodes)

    elif event.event == EventKind.GATE:
        if event.node is None or event.node not in bp.nodes:
            raise SchemaViolationError(f"unknown node {event.node!r}", "node")
        node = bp.nodes[event.node]
        nodes = dict(bp.nodes)
        result = detail.get("result")
        if result == "PASS":
            nodes[node.id] = replace(node, status=NodeStatus.PROVED, attempts=node.attempts + 1)
            new_bp = replace(bp, nodes=nodes)
            blueprints[pid] = _propagate_proved_upward(new_bp, node.id)
        else:
            nodes[node.id] = replace(node, attempts=node.attempts + 1)
            blueprints[pid] = replace(bp, nodes=nodes)

    elif event.event == EventKind.STATE_CHANGE:
        if event.node is not None:
            if event.node not in bp.nodes:
                raise SchemaViolationError(f"unknown node {event.node!r}", "node")
            new_status = NodeStatus(detail["to"])
            nodes = dict(bp.nodes)
            node = nodes[event.node]
            nodes[node.id] = replace(node, status=new_status)
            if new_status == NodeStatus.BLOCKED and node.parent is not None and node.parent in nodes:
                parent = nodes[node.parent]
                for sib_id in parent.children:
                    if sib_id != node.id and sib_id in nodes and nodes[sib_id].status != NodeStatus.PROVED:
                        nodes[sib_id] = replace(nodes[sib_id], status=NodeStatus.DEAD)
                nodes[parent.id] = replace(parent, status=NodeStatus.OPEN, children=[])
            blueprints[pid] = replace(bp, nodes=nodes)
        if "outcome" in detail and detail["outcome"] is not None:
            blueprints[pid] = replace(blueprints[pid], outcome=ProblemOutcome(detail["outcome"]))

    elif event.event == EventKind.FAILURE_RECORDED:
        rec = FailureRecord.from_dict(detail["failure"])
        if rec.pid != pid:
            raise SchemaViolationError(f"failure.pid {rec.pid!r} != event.pid {pid!r}", "failure.pid")
        failures.setdefault(pid, []).append(rec)

    elif event.event in (EventKind.STOP_CHECK, EventKind.BUDGET, EventKind.COMMIT):
        if "outcome" in detail and detail["outcome"] is not None:
            blueprints[pid] = replace(bp, outcome=ProblemOutcome(detail["outcome"]))

    return SSDState(blueprints=blueprints, failures=failures)


def write_ssd_projection(run_dir: Path, state: SSDState) -> None:
    """Materialize SSDState to ssd/blueprint/*.json and ssd/failures/*.jsonl."""
    bp_dir = run_dir / "ssd" / "blueprint"
    fail_dir = run_dir / "ssd" / "failures"
    bp_dir.mkdir(parents=True, exist_ok=True)
    fail_dir.mkdir(parents=True, exist_ok=True)

    for pid, bp in sorted(state.blueprints.items()):
        bp_path = bp_dir / f"{pid}.json"
        bp_path.write_text(json.dumps(bp.to_dict(), indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    for pid, recs in sorted(state.failures.items()):
        fail_path = fail_dir / f"{pid}.jsonl"
        lines = [json.dumps(r.to_dict(), sort_keys=True, ensure_ascii=False) for r in recs]
        fail_path.write_text(("\n".join(lines) + "\n") if lines else "", encoding="utf-8")


def load_ssd_from_disk(run_dir: Path) -> SSDState:
    """Read projected SSD files from disk and parse them strictly."""
    bp_dir = run_dir / "ssd" / "blueprint"
    fail_dir = run_dir / "ssd" / "failures"

    blueprints: dict[str, Blueprint] = {}
    if bp_dir.is_dir():
        for path in sorted(bp_dir.glob("*.json")):
            bp = Blueprint.from_dict(json.loads(path.read_text(encoding="utf-8")))
            blueprints[bp.pid] = bp

    failures: dict[str, list[FailureRecord]] = {pid: [] for pid in blueprints}
    if fail_dir.is_dir():
        for path in sorted(fail_dir.glob("*.jsonl")):
            pid = path.stem
            recs: list[FailureRecord] = []
            for raw_line in path.read_text(encoding="utf-8").splitlines():
                if raw_line.strip():
                    recs.append(FailureRecord.from_dict(json.loads(raw_line)))
            failures[pid] = recs

    return SSDState(blueprints=blueprints, failures=failures)


def verify_ssd_on_disk(run_dir: Path, expected_state: SSDState) -> None:
    """Verify that on-disk ssd/ files match the event-replayed SSDState exactly."""
    disk_state = load_ssd_from_disk(run_dir)
    expected_hash = ssd_state_hash(expected_state)
    disk_hash = ssd_state_hash(disk_state)
    if disk_hash != expected_hash:
        raise SSDTamperError(
            f"on-disk SSD projection tampered: disk_hash={disk_hash} != expected_hash={expected_hash}"
        )


def build_scheduler_view(
    state: SSDState,
    *,
    current_cycle: int,
    cache_by_node: dict[str, CacheEntry] | None = None,
) -> dict[str, Any]:
    """Generate a fresh Scheduler view from projected SSD (§5.2, §5.6 Principle 4).

    Never mutates or derives from a previous view. Includes only frontier nodes,
    non-expired failure records, and valid GAP cache entries matching lean_stmt_sha.
    Excludes proof code and raw gate output.
    """
    cache_map = cache_by_node or {}
    problems_view: list[dict[str, Any]] = []

    for pid in sorted(state.blueprints.keys()):
        bp = state.blueprints[pid]
        frontier: list[dict[str, Any]] = []
        counts: dict[str, int] = {s.value: 0 for s in NodeStatus}

        for nid in sorted(bp.nodes.keys()):
            node = bp.nodes[nid]
            counts[node.status.value] += 1
            if node.status in (NodeStatus.OPEN, NodeStatus.LEAF_READY):
                cached = cache_map.get(nid)
                gaps: list[str] = []
                if (
                    cached is not None
                    and cached.lean_stmt_sha == node.lean_stmt_sha
                    and cached.verdict == PaperVerdict.GAP
                ):
                    gaps = list(cached.gaps)
                frontier.append(
                    {
                        "id": node.id,
                        "parent": node.parent,
                        "status": node.status.value,
                        "informal": node.informal,
                        "lean_stmt": node.lean_stmt,
                        "lean_stmt_sha": node.lean_stmt_sha,
                        "depth": node.depth,
                        "visits": node.visits,
                        "attempts": node.attempts,
                        "cache_gaps": gaps,
                    }
                )

        active_failures = [
            f.to_dict()
            for f in state.failures.get(pid, [])
            if f.is_active(current_cycle)
        ]

        problems_view.append(
            {
                "pid": pid,
                "outcome": bp.outcome.value,
                "target_root_id": bp.target_root_id,
                "target_sha": bp.target_sha,
                "status_counts": counts,
                "frontier": frontier,
                "active_failures": active_failures,
            }
        )

    return {
        "cycle": current_cycle,
        "ssd_hash": ssd_state_hash(state),
        "problems": problems_view,
    }
