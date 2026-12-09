"""Strict JSON schemas and data models for Harness v2.0 (harness_v2_design.md)."""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import StrEnum
from typing import Any


class SchemaViolationError(ValueError):
    """Raised when an agent or storage payload violates a strict schema contract."""

    def __init__(self, reason: str, field_name: str | None = None) -> None:
        self.field_name = field_name
        self.reason = reason
        msg = f"{field_name}: {reason}" if field_name else reason
        super().__init__(msg)


# ---------------------------------------------------------------------------
# Enums
# ---------------------------------------------------------------------------


class NodeStatus(StrEnum):
    OPEN = "OPEN"
    SPLIT = "SPLIT"
    LEAF_READY = "LEAF_READY"
    PROVED = "PROVED"
    DEAD = "DEAD"
    BLOCKED = "BLOCKED"


class RootKind(StrEnum):
    TARGET = "TARGET"
    NEGATION = "NEGATION"


class ProblemOutcome(StrEnum):
    IN_PROGRESS = "IN_PROGRESS"
    SOLVED = "SOLVED"
    DISPROVED = "DISPROVED"
    PARTIAL = "PARTIAL"
    FAILED = "FAILED"


class FailureKind(StrEnum):
    FALSE = "FALSE"
    GAP_LOOP = "GAP_LOOP"
    BLOCKED = "BLOCKED"
    SPLIT_REJECTED = "SPLIT_REJECTED"
    GATE_FAIL = "GATE_FAIL"


class PaperVerdict(StrEnum):
    PASS = "PASS"
    REVISE = "REVISE"
    GAP = "GAP"
    FALSE = "FALSE"


class SchedulerAction(StrEnum):
    PAPER = "PAPER"
    SPLIT = "SPLIT"


class EventKind(StrEnum):
    PROBLEM_INIT = "problem_init"
    SPLIT_CHECK = "split_check"
    PAPER_VERDICT = "paper_verdict"
    GATE = "gate"
    STATE_CHANGE = "state_change"
    FAILURE_RECORDED = "failure_recorded"
    STOP_CHECK = "stop_check"
    BUDGET = "budget"
    COMMIT = "commit"


class RoleKind(StrEnum):
    SCHEDULER = "scheduler"
    PAPER_SKETCH_A = "paper.sketchA"
    PAPER_SKETCH_B = "paper.sketchB"
    PAPER_ATTACK_A = "paper.attackA"
    PAPER_ATTACK_B = "paper.attackB"
    REDTEAM = "redteam"
    LEAN = "lean"


class InputLayer(StrEnum):
    SSD_VIEW = "SSD_view"
    DRAM = "DRAM"
    REGISTER = "REGISTER"


class CallExit(StrEnum):
    OK = "ok"
    RATE_LIMITED = "rate_limited"
    TIMEOUT = "timeout"
    SCHEMA_ERROR = "schema_error"
    VIOLATION = "violation"


class ViolationKind(StrEnum):
    WRITE_OUTSIDE = "write_outside"
    SHA_MISMATCH = "sha_mismatch"
    SCHEMA = "schema"
    GATE_ACCESS = "gate_access"
    AXIOM = "axiom"
    SORRY_SMUGGLE = "sorry_smuggle"


# ---------------------------------------------------------------------------
# Validation helpers
# ---------------------------------------------------------------------------


def _require_dict(data: Any, ctx: str) -> dict[str, Any]:
    if not isinstance(data, dict):
        raise SchemaViolationError(f"expected object, got {type(data).__name__}", ctx)
    return data


def _check_keys(
    data: dict[str, Any],
    required: set[str],
    optional: set[str] | None = None,
    *,
    ctx: str,
) -> None:
    allowed = required | (optional or set())
    missing = sorted(required - set(data.keys()))
    if missing:
        raise SchemaViolationError(f"missing required keys: {missing}", ctx)
    extra = sorted(set(data.keys()) - allowed)
    if extra:
        raise SchemaViolationError(f"unexpected extra keys: {extra}", ctx)


def _require_str(val: Any, name: str, *, non_empty: bool = False) -> str:
    if not isinstance(val, str):
        raise SchemaViolationError(f"expected str, got {type(val).__name__}", name)
    if non_empty and not val.strip():
        raise SchemaViolationError("must be a non-empty string", name)
    return val


def _optional_str(val: Any, name: str, *, non_empty: bool = False) -> str | None:
    if val is None:
        return None
    return _require_str(val, name, non_empty=non_empty)


def _require_int(val: Any, name: str, *, minimum: int | None = None) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise SchemaViolationError(f"expected int, got {type(val).__name__}", name)
    if minimum is not None and val < minimum:
        raise SchemaViolationError(f"must be >= {minimum}, got {val}", name)
    return val


def _optional_int(val: Any, name: str, *, minimum: int | None = None) -> int | None:
    if val is None:
        return None
    return _require_int(val, name, minimum=minimum)


def _require_number(val: Any, name: str, *, minimum: float | None = None) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise SchemaViolationError(f"expected number, got {type(val).__name__}", name)
    fval = float(val)
    if minimum is not None and fval < minimum:
        raise SchemaViolationError(f"must be >= {minimum}, got {fval}", name)
    return fval


def _require_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise SchemaViolationError(f"expected bool, got {type(val).__name__}", name)
    return val


def _require_str_list(val: Any, name: str, *, non_empty_items: bool = False) -> list[str]:
    if not isinstance(val, list):
        raise SchemaViolationError(f"expected list[str], got {type(val).__name__}", name)
    out: list[str] = []
    for idx, item in enumerate(val):
        out.append(_require_str(item, f"{name}[{idx}]", non_empty=non_empty_items))
    return out


def _require_enum(val: Any, enum_cls: type[StrEnum], name: str) -> Any:
    raw = _require_str(val, name)
    try:
        return enum_cls(raw)
    except ValueError as exc:
        valid = [e.value for e in enum_cls]
        raise SchemaViolationError(f"invalid value {raw!r}; expected one of {valid}", name) from exc


# ---------------------------------------------------------------------------
# SSD: Blueprint & Failure Records (§5.2)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BlueprintNode:
    id: str
    parent: str | None
    children: list[str]
    status: NodeStatus
    informal: str
    lean_stmt: str
    lean_stmt_sha: str
    split_check: str | None
    depth: int
    visits: int
    attempts: int
    created_cycle: int
    root_kind: RootKind | None = None
    skeleton: str | None = None  # parent proof using children as lemmas (set by a passed split)

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "parent": self.parent,
            "children": list(self.children),
            "status": self.status.value,
            "informal": self.informal,
            "lean_stmt": self.lean_stmt,
            "lean_stmt_sha": self.lean_stmt_sha,
            "split_check": self.split_check,
            "depth": self.depth,
            "visits": self.visits,
            "attempts": self.attempts,
            "created_cycle": self.created_cycle,
            "root_kind": self.root_kind.value if self.root_kind is not None else None,
            "skeleton": self.skeleton,
        }

    @classmethod
    def from_dict(cls, data: Any) -> BlueprintNode:
        d = _require_dict(data, "BlueprintNode")
        _check_keys(
            d,
            {
                "id",
                "parent",
                "children",
                "status",
                "informal",
                "lean_stmt",
                "lean_stmt_sha",
                "split_check",
                "depth",
                "visits",
                "attempts",
                "created_cycle",
            },
            {"root_kind", "skeleton"},
            ctx="BlueprintNode",
        )
        rk_raw = d.get("root_kind")
        rk = _require_enum(rk_raw, RootKind, "root_kind") if rk_raw is not None else None
        return cls(
            id=_require_str(d["id"], "id", non_empty=True),
            parent=_optional_str(d["parent"], "parent", non_empty=True),
            children=_require_str_list(d["children"], "children", non_empty_items=True),
            status=_require_enum(d["status"], NodeStatus, "status"),
            informal=_require_str(d["informal"], "informal"),
            lean_stmt=_require_str(d["lean_stmt"], "lean_stmt", non_empty=True),
            lean_stmt_sha=_require_str(d["lean_stmt_sha"], "lean_stmt_sha", non_empty=True),
            split_check=_optional_str(d["split_check"], "split_check"),
            depth=_require_int(d["depth"], "depth", minimum=0),
            visits=_require_int(d["visits"], "visits", minimum=0),
            attempts=_require_int(d["attempts"], "attempts", minimum=0),
            created_cycle=_require_int(d["created_cycle"], "created_cycle", minimum=0),
            root_kind=rk,
            skeleton=_optional_str(d.get("skeleton"), "skeleton", non_empty=True),
        )


@dataclass(frozen=True)
class Blueprint:
    pid: str
    target_root_id: str
    target_sha: str
    negation_root_id: str | None
    negation_sha: str | None
    outcome: ProblemOutcome
    nodes: dict[str, BlueprintNode] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "pid": self.pid,
            "target_root_id": self.target_root_id,
            "target_sha": self.target_sha,
            "negation_root_id": self.negation_root_id,
            "negation_sha": self.negation_sha,
            "outcome": self.outcome.value,
            "nodes": {nid: self.nodes[nid].to_dict() for nid in sorted(self.nodes.keys())},
        }

    @classmethod
    def from_dict(cls, data: Any) -> Blueprint:
        d = _require_dict(data, "Blueprint")
        _check_keys(
            d,
            {"pid", "target_root_id", "target_sha", "outcome", "nodes"},
            {"negation_root_id", "negation_sha"},
            ctx="Blueprint",
        )
        nodes_raw = _require_dict(d["nodes"], "nodes")
        nodes: dict[str, BlueprintNode] = {}
        for nid, nval in nodes_raw.items():
            node = BlueprintNode.from_dict(nval)
            if node.id != nid:
                raise SchemaViolationError(f"node key {nid!r} != node.id {node.id!r}", "nodes")
            nodes[nid] = node
        return cls(
            pid=_require_str(d["pid"], "pid", non_empty=True),
            target_root_id=_require_str(d["target_root_id"], "target_root_id", non_empty=True),
            target_sha=_require_str(d["target_sha"], "target_sha", non_empty=True),
            negation_root_id=_optional_str(d.get("negation_root_id"), "negation_root_id", non_empty=True),
            negation_sha=_optional_str(d.get("negation_sha"), "negation_sha", non_empty=True),
            outcome=_require_enum(d["outcome"], ProblemOutcome, "outcome"),
            nodes=nodes,
        )


@dataclass(frozen=True)
class FailureRecord:
    pid: str
    node: str
    kind: FailureKind
    claim: str
    reason: str
    evidence: str
    cycle: int
    expires_after_cycles: int

    def is_active(self, current_cycle: int) -> bool:
        """Return True if the record has not expired at current_cycle."""
        return current_cycle < self.cycle + self.expires_after_cycles

    def to_dict(self) -> dict[str, Any]:
        return {
            "pid": self.pid,
            "node": self.node,
            "kind": self.kind.value,
            "claim": self.claim,
            "reason": self.reason,
            "evidence": self.evidence,
            "cycle": self.cycle,
            "expires_after_cycles": self.expires_after_cycles,
        }

    @classmethod
    def from_dict(cls, data: Any) -> FailureRecord:
        d = _require_dict(data, "FailureRecord")
        _check_keys(
            d,
            {"pid", "node", "kind", "claim", "reason", "evidence", "cycle", "expires_after_cycles"},
            ctx="FailureRecord",
        )
        return cls(
            pid=_require_str(d["pid"], "pid", non_empty=True),
            node=_require_str(d["node"], "node", non_empty=True),
            kind=_require_enum(d["kind"], FailureKind, "kind"),
            claim=_require_str(d["claim"], "claim", non_empty=True),
            reason=_require_str(d["reason"], "reason", non_empty=True),
            evidence=_require_str(d["evidence"], "evidence"),
            cycle=_require_int(d["cycle"], "cycle", minimum=0),
            expires_after_cycles=_require_int(d["expires_after_cycles"], "expires_after_cycles", minimum=1),
        )


# ---------------------------------------------------------------------------
# DRAM / Cache / Register (§5.3–§5.5)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TaskPacket:
    """DRAM layer: single-cycle task packet for Paper session (§5.3)."""

    cycle: int
    pid: str
    node: str
    action: SchedulerAction
    informal: str
    lean_stmt: str
    parent_informal: str | None
    failures: list[FailureRecord]
    k: int
    lean_context: str = ""

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "cycle": self.cycle,
            "pid": self.pid,
            "node": self.node,
            "action": self.action.value,
            "informal": self.informal,
            "lean_stmt": self.lean_stmt,
            "parent_informal": self.parent_informal,
            "failures": [f.to_dict() for f in self.failures],
            "k": self.k,
        }
        if self.lean_context:
            out["lean_context"] = self.lean_context
        return out

    @classmethod
    def from_dict(cls, data: Any) -> TaskPacket:
        d = _require_dict(data, "TaskPacket")
        _check_keys(
            d,
            {"cycle", "pid", "node", "action", "informal", "lean_stmt", "parent_informal", "failures", "k"},
            {"lean_context"},
            ctx="TaskPacket",
        )
        if not isinstance(d["failures"], list):
            raise SchemaViolationError("expected list", "failures")
        return cls(
            cycle=_require_int(d["cycle"], "cycle", minimum=0),
            pid=_require_str(d["pid"], "pid", non_empty=True),
            node=_require_str(d["node"], "node", non_empty=True),
            action=_require_enum(d["action"], SchedulerAction, "action"),
            informal=_require_str(d["informal"], "informal"),
            lean_stmt=_require_str(d["lean_stmt"], "lean_stmt", non_empty=True),
            parent_informal=_optional_str(d["parent_informal"], "parent_informal"),
            failures=[FailureRecord.from_dict(item) for item in d["failures"]],
            k=_require_int(d["k"], "k", minimum=1),
            lean_context=_optional_str(d.get("lean_context"), "lean_context") or "",
        )


@dataclass(frozen=True)
class CacheEntry:
    """Cache layer: distilled Paper session verdict per node (§5.4)."""

    node: str
    lean_stmt_sha: str
    verdict: PaperVerdict
    outline: list[str]
    gaps: list[str]
    refs: list[str]
    session: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "node": self.node,
            "lean_stmt_sha": self.lean_stmt_sha,
            "verdict": self.verdict.value,
            "outline": list(self.outline),
            "gaps": list(self.gaps),
            "refs": list(self.refs),
            "session": self.session,
        }

    @classmethod
    def from_dict(cls, data: Any) -> CacheEntry:
        d = _require_dict(data, "CacheEntry")
        _check_keys(
            d,
            {"node", "lean_stmt_sha", "verdict", "outline", "gaps", "refs", "session"},
            ctx="CacheEntry",
        )
        return cls(
            node=_require_str(d["node"], "node", non_empty=True),
            lean_stmt_sha=_require_str(d["lean_stmt_sha"], "lean_stmt_sha", non_empty=True),
            verdict=_require_enum(d["verdict"], PaperVerdict, "verdict"),
            outline=_require_str_list(d["outline"], "outline"),
            gaps=_require_str_list(d["gaps"], "gaps"),
            refs=_require_str_list(d["refs"], "refs"),
            session=_require_str(d["session"], "session", non_empty=True),
        )


@dataclass(frozen=True)
class RegisterPacket:
    """Register layer: strictly Lean-only input for the Lean agent (§5.5)."""

    node: str
    lean_stmt: str
    outline: list[str]
    refs: list[str]
    last_errors: list[str]
    write_path: str

    def __post_init__(self) -> None:
        if len(self.last_errors) > 3:
            raise SchemaViolationError(
                f"last_errors must contain at most 3 entries, got {len(self.last_errors)}",
                "last_errors",
            )

    def to_dict(self) -> dict[str, Any]:
        return {
            "node": self.node,
            "lean_stmt": self.lean_stmt,
            "outline": list(self.outline),
            "refs": list(self.refs),
            "last_errors": list(self.last_errors),
            "write_path": self.write_path,
        }

    @classmethod
    def from_dict(cls, data: Any) -> RegisterPacket:
        d = _require_dict(data, "RegisterPacket")
        _check_keys(
            d,
            {"node", "lean_stmt", "outline", "refs", "last_errors", "write_path"},
            ctx="RegisterPacket",
        )
        return cls(
            node=_require_str(d["node"], "node", non_empty=True),
            lean_stmt=_require_str(d["lean_stmt"], "lean_stmt", non_empty=True),
            outline=_require_str_list(d["outline"], "outline"),
            refs=_require_str_list(d["refs"], "refs"),
            last_errors=_require_str_list(d["last_errors"], "last_errors"),
            write_path=_require_str(d["write_path"], "write_path", non_empty=True),
        )


# ---------------------------------------------------------------------------
# Role Outputs (strict agent JSON contracts, §6)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SplitChildSpec:
    informal: str
    lean_stmt: str

    def to_dict(self) -> dict[str, Any]:
        return {"informal": self.informal, "lean_stmt": self.lean_stmt}

    @classmethod
    def from_dict(cls, data: Any) -> SplitChildSpec:
        d = _require_dict(data, "SplitChildSpec")
        _check_keys(d, {"informal", "lean_stmt"}, ctx="SplitChildSpec")
        return cls(
            informal=_require_str(d["informal"], "informal", non_empty=True),
            lean_stmt=_require_str(d["lean_stmt"], "lean_stmt", non_empty=True),
        )


@dataclass(frozen=True)
class SchedulerOutput:
    action: SchedulerAction
    pid: str
    node: str
    parent_proof_skeleton: str | None = None
    children: list[SplitChildSpec] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "action": self.action.value,
            "pid": self.pid,
            "node": self.node,
        }
        if self.action == SchedulerAction.SPLIT:
            out["parent_proof_skeleton"] = self.parent_proof_skeleton
            out["children"] = [c.to_dict() for c in self.children]
        return out

    @classmethod
    def from_dict(cls, data: Any) -> SchedulerOutput:
        d = _require_dict(data, "SchedulerOutput")
        action = _require_enum(d.get("action"), SchedulerAction, "action")
        if action == SchedulerAction.PAPER:
            _check_keys(d, {"action", "pid", "node"}, ctx="SchedulerOutput[PAPER]")
            return cls(
                action=action,
                pid=_require_str(d["pid"], "pid", non_empty=True),
                node=_require_str(d["node"], "node", non_empty=True),
            )
        _check_keys(
            d,
            {"action", "pid", "node", "parent_proof_skeleton", "children"},
            ctx="SchedulerOutput[SPLIT]",
        )
        raw_children = d["children"]
        if not isinstance(raw_children, list) or len(raw_children) == 0:
            raise SchemaViolationError("SPLIT requires at least one child lemma", "children")
        return cls(
            action=action,
            pid=_require_str(d["pid"], "pid", non_empty=True),
            node=_require_str(d["node"], "node", non_empty=True),
            parent_proof_skeleton=_require_str(
                d["parent_proof_skeleton"], "parent_proof_skeleton", non_empty=True
            ),
            children=[SplitChildSpec.from_dict(c) for c in raw_children],
        )


@dataclass(frozen=True)
class PaperVerdictOutput:
    verdict: PaperVerdict
    outline: list[str]
    gaps: list[str]
    refs: list[str]
    reason: str | None = None
    target_sketch: str | None = None

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "verdict": self.verdict.value,
            "outline": list(self.outline),
            "gaps": list(self.gaps),
            "refs": list(self.refs),
        }
        if self.reason is not None:
            out["reason"] = self.reason
        if self.target_sketch is not None:
            out["target_sketch"] = self.target_sketch
        return out

    @classmethod
    def from_dict(cls, data: Any, *, max_k: int) -> PaperVerdictOutput:
        d = _require_dict(data, "PaperVerdictOutput")
        _check_keys(
            d,
            {"verdict", "outline", "gaps", "refs"},
            {"reason", "target_sketch"},
            ctx="PaperVerdictOutput",
        )
        verdict = _require_enum(d["verdict"], PaperVerdict, "verdict")
        outline = _require_str_list(d["outline"], "outline", non_empty_items=True)
        gaps = _require_str_list(d["gaps"], "gaps", non_empty_items=True)
        refs = _require_str_list(d["refs"], "refs", non_empty_items=True)
        reason = _optional_str(d.get("reason"), "reason", non_empty=True)
        target_sketch = _optional_str(d.get("target_sketch"), "target_sketch", non_empty=True)
        if target_sketch is not None and target_sketch not in ("A", "B"):
            raise SchemaViolationError(
                f"target_sketch must be 'A' or 'B', got {target_sketch!r}", "target_sketch"
            )

        if verdict == PaperVerdict.PASS:
            if not outline:
                raise SchemaViolationError("PASS verdict requires non-empty outline", "outline")
            if len(outline) > max_k:
                raise SchemaViolationError(
                    f"PASS verdict outline length {len(outline)} exceeds k={max_k}", "outline"
                )
            if gaps:
                raise SchemaViolationError("PASS verdict must have empty gaps", "gaps")
        elif verdict in (PaperVerdict.GAP, PaperVerdict.REVISE):
            if not gaps:
                raise SchemaViolationError(f"{verdict.value} verdict requires at least one gap", "gaps")
        elif verdict == PaperVerdict.FALSE:
            if not reason:
                raise SchemaViolationError("FALSE verdict requires a non-empty reason", "reason")

        return cls(
            verdict=verdict,
            outline=outline,
            gaps=gaps,
            refs=refs,
            reason=reason,
            target_sketch=target_sketch,
        )


# ---------------------------------------------------------------------------
# Logging Schemas (§7.1–§7.3)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TokenUsage:
    input: int | None
    cached_input: int | None
    output: int | None
    reasoning: int | None
    source: str | None  # "cli_reported" | None (never estimated)

    def __post_init__(self) -> None:
        if self.source not in ("cli_reported", None):
            raise SchemaViolationError(
                f"tokens.source must be 'cli_reported' or None, got {self.source!r}", "tokens.source"
            )
        if self.source is None and any(
            v is not None for v in (self.input, self.cached_input, self.output, self.reasoning)
        ):
            raise SchemaViolationError(
                "token counts must be null when source is null (no estimates allowed)", "tokens"
            )

    def to_dict(self) -> dict[str, Any]:
        return {
            "input": self.input,
            "cached_input": self.cached_input,
            "output": self.output,
            "reasoning": self.reasoning,
            "source": self.source,
        }

    @classmethod
    def from_dict(cls, data: Any) -> TokenUsage:
        d = _require_dict(data, "TokenUsage")
        _check_keys(d, {"input", "cached_input", "output", "reasoning", "source"}, ctx="TokenUsage")
        return cls(
            input=_optional_int(d["input"], "tokens.input", minimum=0),
            cached_input=_optional_int(d["cached_input"], "tokens.cached_input", minimum=0),
            output=_optional_int(d["output"], "tokens.output", minimum=0),
            reasoning=_optional_int(d["reasoning"], "tokens.reasoning", minimum=0),
            source=_optional_str(d["source"], "tokens.source"),
        )


@dataclass(frozen=True)
class InstructionRef:
    template_id: str
    template_sha: str
    prompt_sha: str
    prompt_path: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "template_id": self.template_id,
            "template_sha": self.template_sha,
            "prompt_sha": self.prompt_sha,
            "prompt_path": self.prompt_path,
        }

    @classmethod
    def from_dict(cls, data: Any) -> InstructionRef:
        d = _require_dict(data, "InstructionRef")
        _check_keys(
            d,
            {"template_id", "template_sha", "prompt_sha", "prompt_path"},
            ctx="InstructionRef",
        )
        return cls(
            template_id=_require_str(d["template_id"], "instruction.template_id", non_empty=True),
            template_sha=_require_str(d["template_sha"], "instruction.template_sha", non_empty=True),
            prompt_sha=_require_str(d["prompt_sha"], "instruction.prompt_sha", non_empty=True),
            prompt_path=_require_str(d["prompt_path"], "instruction.prompt_path", non_empty=True),
        )


@dataclass(frozen=True)
class OutputRef:
    path: str
    sha: str
    schema_valid: bool

    def to_dict(self) -> dict[str, Any]:
        return {"path": self.path, "sha": self.sha, "schema_valid": self.schema_valid}

    @classmethod
    def from_dict(cls, data: Any) -> OutputRef:
        d = _require_dict(data, "OutputRef")
        _check_keys(d, {"path", "sha", "schema_valid"}, ctx="OutputRef")
        return cls(
            path=_require_str(d["path"], "output.path", non_empty=True),
            sha=_require_str(d["sha"], "output.sha", non_empty=True),
            schema_valid=_require_bool(d["schema_valid"], "output.schema_valid"),
        )


@dataclass(frozen=True)
class CallLog:
    """One line in logs/calls.jsonl (§7.1)."""

    call_id: str
    run_id: str
    harness_sha: str
    cycle: int
    pid: str
    node: str
    role: RoleKind
    pool: str
    model: str
    model_params: dict[str, Any]
    started_at: str
    ended_at: str
    duration_s: float
    tokens: TokenUsage
    instruction: InstructionRef
    input_layer: InputLayer
    input_sha: str
    output: OutputRef
    exit: CallExit

    def to_dict(self) -> dict[str, Any]:
        return {
            "call_id": self.call_id,
            "run_id": self.run_id,
            "harness_sha": self.harness_sha,
            "cycle": self.cycle,
            "pid": self.pid,
            "node": self.node,
            "role": self.role.value,
            "pool": self.pool,
            "model": self.model,
            "model_params": dict(self.model_params),
            "started_at": self.started_at,
            "ended_at": self.ended_at,
            "duration_s": self.duration_s,
            "tokens": self.tokens.to_dict(),
            "instruction": self.instruction.to_dict(),
            "input_layer": self.input_layer.value,
            "input_sha": self.input_sha,
            "output": self.output.to_dict(),
            "exit": self.exit.value,
        }

    @classmethod
    def from_dict(cls, data: Any) -> CallLog:
        d = _require_dict(data, "CallLog")
        _check_keys(
            d,
            {
                "call_id",
                "run_id",
                "harness_sha",
                "cycle",
                "pid",
                "node",
                "role",
                "pool",
                "model",
                "model_params",
                "started_at",
                "ended_at",
                "duration_s",
                "tokens",
                "instruction",
                "input_layer",
                "input_sha",
                "output",
                "exit",
            },
            ctx="CallLog",
        )
        return cls(
            call_id=_require_str(d["call_id"], "call_id", non_empty=True),
            run_id=_require_str(d["run_id"], "run_id", non_empty=True),
            harness_sha=_require_str(d["harness_sha"], "harness_sha", non_empty=True),
            cycle=_require_int(d["cycle"], "cycle", minimum=0),
            pid=_require_str(d["pid"], "pid", non_empty=True),
            node=_require_str(d["node"], "node", non_empty=True),
            role=_require_enum(d["role"], RoleKind, "role"),
            pool=_require_str(d["pool"], "pool", non_empty=True),
            model=_require_str(d["model"], "model", non_empty=True),
            model_params=_require_dict(d["model_params"], "model_params"),
            started_at=_require_str(d["started_at"], "started_at", non_empty=True),
            ended_at=_require_str(d["ended_at"], "ended_at", non_empty=True),
            duration_s=_require_number(d["duration_s"], "duration_s", minimum=0.0),
            tokens=TokenUsage.from_dict(d["tokens"]),
            instruction=InstructionRef.from_dict(d["instruction"]),
            input_layer=_require_enum(d["input_layer"], InputLayer, "input_layer"),
            input_sha=_require_str(d["input_sha"], "input_sha", non_empty=True),
            output=OutputRef.from_dict(d["output"]),
            exit=_require_enum(d["exit"], CallExit, "exit"),
        )


@dataclass(frozen=True)
class EventRecord:
    """One line in append-only logs/events.jsonl with hash-chain links (§7.2, §5.6)."""

    seq: int
    ts: str
    cycle: int
    pid: str
    node: str | None
    event: EventKind
    detail: dict[str, Any]
    prev_hash: str
    ssd_hash: str
    event_hash: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "seq": self.seq,
            "ts": self.ts,
            "cycle": self.cycle,
            "pid": self.pid,
            "node": self.node,
            "event": self.event.value,
            "detail": dict(self.detail),
            "prev_hash": self.prev_hash,
            "ssd_hash": self.ssd_hash,
            "event_hash": self.event_hash,
        }

    @classmethod
    def from_dict(cls, data: Any) -> EventRecord:
        d = _require_dict(data, "EventRecord")
        _check_keys(
            d,
            {"seq", "ts", "cycle", "pid", "node", "event", "detail", "prev_hash", "ssd_hash", "event_hash"},
            ctx="EventRecord",
        )
        return cls(
            seq=_require_int(d["seq"], "seq", minimum=0),
            ts=_require_str(d["ts"], "ts", non_empty=True),
            cycle=_require_int(d["cycle"], "cycle", minimum=0),
            pid=_require_str(d["pid"], "pid", non_empty=True),
            node=_optional_str(d["node"], "node", non_empty=True),
            event=_require_enum(d["event"], EventKind, "event"),
            detail=_require_dict(d["detail"], "detail"),
            prev_hash=_require_str(d["prev_hash"], "prev_hash", non_empty=True),
            ssd_hash=_require_str(d["ssd_hash"], "ssd_hash", non_empty=True),
            event_hash=_require_str(d["event_hash"], "event_hash", non_empty=True),
        )


@dataclass(frozen=True)
class ViolationRecord:
    """One line in logs/violations.jsonl (§7.3)."""

    ts: str
    call_id: str | None
    role: str
    kind: ViolationKind
    detail: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "ts": self.ts,
            "call_id": self.call_id,
            "role": self.role,
            "kind": self.kind.value,
            "detail": self.detail,
        }

    @classmethod
    def from_dict(cls, data: Any) -> ViolationRecord:
        d = _require_dict(data, "ViolationRecord")
        _check_keys(d, {"ts", "call_id", "role", "kind", "detail"}, ctx="ViolationRecord")
        return cls(
            ts=_require_str(d["ts"], "ts", non_empty=True),
            call_id=_optional_str(d["call_id"], "call_id", non_empty=True),
            role=_require_str(d["role"], "role", non_empty=True),
            kind=_require_enum(d["kind"], ViolationKind, "kind"),
            detail=_require_str(d["detail"], "detail", non_empty=True),
        )
