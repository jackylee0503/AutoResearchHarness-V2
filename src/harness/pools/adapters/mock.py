"""Deterministic scripted agent for paid-call-free end-to-end tests (§5 Phase 2).

Script format: {"<role>": [step, ...], ...}. Each step is consumed once, in order, and is either
a plain string (stdout) or an object:
    {"stdout": str | object, "writes": {"<path relative to cwd>": "<content>"}, "exit": "ok",
     "tokens": {"input": int, "output": int, ...}}   # reported as cli_reported; omitted → null
An object `stdout` is serialized as JSON, so scripts can hold agent JSON outputs readably.
`writes` simulates an agent editing files in its cwd (e.g. the Lean agent writing Attempt.lean).
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from harness.core.schemas import CallExit, TokenUsage
from harness.pools.adapters.base import NULL_TOKENS, AdapterResult


class MockScriptExhausted(RuntimeError):
    """The scenario asked for more calls of a role than the script provides."""


class MockAdapter:
    def __init__(self, name: str, script: dict[str, list[Any]]) -> None:
        self.name = name
        self._queues = {role: list(steps) for role, steps in script.items()}

    @classmethod
    def from_file(cls, name: str, path: Path) -> MockAdapter:
        return cls(name, json.loads(path.read_text(encoding="utf-8")))

    def remaining(self, role: str) -> int:
        return len(self._queues.get(role, []))

    def run(self, prompt: str, *, role: str, cwd: Path, timeout_s: float) -> AdapterResult:
        queue = self._queues.get(role)
        if not queue:
            raise MockScriptExhausted(f"mock pool {self.name!r}: no scripted step left for role {role!r}")
        step = queue.pop(0)
        if isinstance(step, str):
            step = {"stdout": step}

        for rel_path, content in step.get("writes", {}).items():
            target = cwd / rel_path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(content, encoding="utf-8")

        stdout = step.get("stdout", "")
        if not isinstance(stdout, str):
            stdout = json.dumps(stdout, ensure_ascii=False)
        tokens = NULL_TOKENS
        if "tokens" in step:
            t = step["tokens"]
            tokens = TokenUsage(input=t.get("input"), cached_input=t.get("cached_input"),
                                output=t.get("output"), reasoning=t.get("reasoning"), source="cli_reported")
        return AdapterResult(
            stdout=stdout,
            exit_kind=CallExit(step.get("exit", "ok")),
            tokens=tokens,
            raw_log=stdout,
            model="mock",
        )
