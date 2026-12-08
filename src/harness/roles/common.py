"""Shared plumbing for roles: the call signature roles receive, and output parsing helpers.

Roles never touch files or memory (§6). They get an `AgentCall` from the runner, which owns
archiving, call logging and violation logging, and they hand it a `parse` function so the
runner can record whether the output met its schema.
"""

from __future__ import annotations

import json
import re
from collections.abc import Callable
from typing import Any, Protocol, TypeVar

from harness.core.schemas import InputLayer, RoleKind, SchemaViolationError

T = TypeVar("T")


class AgentCall(Protocol):
    def __call__(
        self,
        role: RoleKind,
        template_id: str,
        input_layer: InputLayer,
        payload: dict[str, Any],
        parse: Callable[[str], T],
    ) -> T: ...


class AgentCallError(RuntimeError):
    """An agent call produced no usable output (rate limit, timeout, schema error)."""

    def __init__(self, call_id: str, exit_kind: str, detail: str) -> None:
        super().__init__(f"{call_id}: {exit_kind}: {detail}")
        self.call_id = call_id
        self.exit_kind = exit_kind


_FENCE = re.compile(r"```(?:json)?\s*(.*?)```", re.DOTALL)


def extract_json_object(text: str) -> dict[str, Any]:
    """Find the agent's JSON object: whole text, a fenced block, or the first `{...}`."""
    candidates = [text.strip(), *(m.strip() for m in _FENCE.findall(text))]
    for cand in candidates:
        try:
            obj = json.loads(cand)
        except json.JSONDecodeError:
            continue
        if isinstance(obj, dict):
            return obj
    start = text.find("{")
    if start >= 0:
        try:
            obj, _ = json.JSONDecoder().raw_decode(text[start:])
            if isinstance(obj, dict):
                return obj
        except json.JSONDecodeError:
            pass
    raise SchemaViolationError("no JSON object found in agent output")


def non_empty_text(text: str) -> str:
    if not text.strip():
        raise SchemaViolationError("empty agent output")
    return text


def strip_lean_comments(src: str) -> str:
    """Remove `-- line` and (nested) `/- block -/` comments, including doc comments."""
    out: list[str] = []
    i, depth, n = 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)
