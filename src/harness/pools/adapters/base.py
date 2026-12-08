"""Common adapter interface (§2.1): prompt + cwd + timeout in, (stdout, exit, tokens, raw log) out.

Adapters know nothing about the harness domain: no blueprint, no memory layers, no gate.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Protocol

from harness.core.schemas import CallExit, TokenUsage

NULL_TOKENS = TokenUsage(input=None, cached_input=None, output=None, reasoning=None, source=None)


@dataclass(frozen=True)
class AdapterResult:
    stdout: str
    exit_kind: CallExit
    tokens: TokenUsage
    raw_log: str
    model: str


class Adapter(Protocol):
    name: str

    def run(self, prompt: str, *, role: str, cwd: Path, timeout_s: float) -> AdapterResult:
        """Run one agent call. `role` is only informational for real CLIs (mock uses it)."""
        ...
