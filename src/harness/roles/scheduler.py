"""② Scheduler: SSD view in, one validated task or split decision out (design §4)."""

from __future__ import annotations

from typing import Any

from harness.core.schemas import (
    InputLayer,
    NodeStatus,
    RoleKind,
    SchedulerAction,
    SchedulerOutput,
    SchemaViolationError,
)
from harness.roles.common import AgentCall, extract_json_object


def validate_choice(out: SchedulerOutput, view: dict[str, Any]) -> SchedulerOutput:
    """The scheduler may only pick a frontier node, and only an action its state allows."""
    frontier = {
        (p["pid"], n["id"]): n for p in view["problems"] for n in p["frontier"]
    }
    node = frontier.get((out.pid, out.node))
    if node is None:
        raise SchemaViolationError(f"{out.pid}/{out.node} is not a frontier node", "node")
    if node["status"] != NodeStatus.OPEN.value:
        raise SchemaViolationError(f"node {out.node} is {node['status']}, not OPEN", "node")
    if out.action == SchedulerAction.SPLIT and not node["cache_gaps"]:
        raise SchemaViolationError("SPLIT requires a cached GAP verdict for the node", "action")
    if out.action == SchedulerAction.PAPER and node["cache_gaps"]:
        raise SchemaViolationError("node already has GAP cache: split it instead of re-papering", "action")
    return out


def run_scheduler(call: AgentCall, view: dict[str, Any]) -> SchedulerOutput:
    def parse(raw: str) -> SchedulerOutput:
        return validate_choice(SchedulerOutput.from_dict(extract_json_object(raw)), view)

    return call(RoleKind.SCHEDULER, "scheduler", InputLayer.SSD_VIEW, view, parse)
