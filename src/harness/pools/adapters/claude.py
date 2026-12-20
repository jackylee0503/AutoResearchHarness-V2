"""Claude Code CLI adapter (`claude -p --output-format json --no-session-persistence`).

Token mapping follows context/phase0_findings.md §2:
- input        = usage.input_tokens + usage.cache_creation_input_tokens
- cached_input = usage.cache_read_input_tokens
- output       = usage.output_tokens
- reasoning    = usage.output_tokens_details.thinking_tokens (None if omitted)
- source       = "cli_reported" when `usage` is present, else all-null (never estimated)
"""

from __future__ import annotations

import json
import os
import re
from pathlib import Path
from typing import Any

from harness.core.proc import ProcessResult, run_process
from harness.core.schemas import CallExit, RoleKind, TokenUsage
from harness.pools.adapters.base import NULL_TOKENS, AdapterResult, combine_raw_log

LEAN_ALLOWED_TOOLS = "Read,Edit,Write,Bash"

_RATE_LIMIT_PATTERNS = (
    re.compile(r"rate[_\s-]?limit", re.IGNORECASE),
    re.compile(r"usage limit reached", re.IGNORECASE),
    re.compile(r"\b429\b"),
    re.compile(r"too many requests", re.IGNORECASE),
)


def _is_rate_limited(data: dict[str, Any], proc: ProcessResult) -> bool:
    if data.get("api_error_status") == 429:
        return True
    result_text = data.get("result")
    haystack = "\n".join(
        part for part in (result_text if isinstance(result_text, str) else "", proc.stderr) if part
    )
    return bool(
        (data.get("is_error") or proc.returncode != 0)
        and any(pat.search(haystack) for pat in _RATE_LIMIT_PATTERNS)
    )


def _extract_model(data: dict[str, Any], requested: str = "") -> str:
    """The model that did the work. The CLI also lists its auxiliary small-model request, often
    first and, on short calls, with more output than the main model. So: ignore Haiku entries unless
    Haiku was requested or nothing else is listed, then take the entry with the most output."""
    model_usage = data.get("modelUsage")
    if isinstance(model_usage, dict) and model_usage:
        keys = list(model_usage)
        if "haiku" not in requested.lower():
            keys = [k for k in keys if "haiku" not in k.lower()] or keys

        def out(key: str) -> int:
            entry = model_usage[key]
            n = entry.get("outputTokens") if isinstance(entry, dict) else None
            return n if isinstance(n, int) else 0

        key = max(keys, key=out)  # ties keep the first key
        entry = model_usage[key]
        if isinstance(entry, dict) and isinstance(entry.get("canonicalModel"), str):
            return entry["canonicalModel"]
        return str(key)
    model = data.get("model")
    return model if isinstance(model, str) else ""


def _extract_tokens(data: dict[str, Any]) -> TokenUsage:
    usage = data.get("usage")
    if not isinstance(usage, dict):
        return NULL_TOKENS
    raw_input = usage.get("input_tokens")
    cache_create = usage.get("cache_creation_input_tokens")
    if isinstance(raw_input, int) or isinstance(cache_create, int):
        input_total: int | None = (raw_input if isinstance(raw_input, int) else 0) + (
            cache_create if isinstance(cache_create, int) else 0
        )
    else:
        input_total = None
    cached = usage.get("cache_read_input_tokens")
    output = usage.get("output_tokens")
    details = usage.get("output_tokens_details")
    reasoning = details.get("thinking_tokens") if isinstance(details, dict) else None
    return TokenUsage(
        input=input_total,
        cached_input=cached if isinstance(cached, int) else None,
        output=output if isinstance(output, int) else None,
        reasoning=reasoning if isinstance(reasoning, int) else None,
        source="cli_reported",
    )


def parse_result(proc: ProcessResult, *, default_model: str = "") -> AdapterResult:
    raw_log = combine_raw_log(proc)
    if proc.timed_out:
        return AdapterResult(
            stdout="", exit_kind=CallExit.TIMEOUT, tokens=NULL_TOKENS, raw_log=raw_log, model=default_model
        )

    stripped = proc.stdout.strip()
    try:
        parsed = json.loads(stripped) if stripped else None
    except json.JSONDecodeError:
        parsed = None

    if not isinstance(parsed, dict):
        # Check plain-text rate limit in stderr/stdout when CLI crashed before emitting JSON.
        if proc.returncode != 0 and any(pat.search(raw_log) for pat in _RATE_LIMIT_PATTERNS):
            exit_kind = CallExit.RATE_LIMITED
        else:
            exit_kind = CallExit.SCHEMA_ERROR
        return AdapterResult(
            stdout="", exit_kind=exit_kind, tokens=NULL_TOKENS, raw_log=raw_log, model=default_model
        )

    model = _extract_model(parsed, default_model) or default_model
    tokens = _extract_tokens(parsed)
    result_text = parsed.get("result")
    stdout = result_text if isinstance(result_text, str) else ""

    if _is_rate_limited(parsed, proc):
        exit_kind = CallExit.RATE_LIMITED
    elif parsed.get("is_error") or proc.returncode != 0:
        exit_kind = CallExit.SCHEMA_ERROR
    else:
        exit_kind = CallExit.OK

    return AdapterResult(
        stdout=stdout, exit_kind=exit_kind, tokens=tokens, raw_log=raw_log, model=model
    )


def worker_env() -> dict[str, str]:
    """Environment for a `claude -p` worker: no auto-memory.

    With auto-memory on, a worker writes notes under ~/.claude/projects/<cwd>/memory that every
    later call in the same folder reads, so one call's verdict ("this node is too big, just ask
    for a split") silently becomes the next call's instruction.
    """
    return {**os.environ, "CLAUDE_CODE_DISABLE_AUTO_MEMORY": "1"}


class ClaudeAdapter:
    def __init__(
        self,
        name: str,
        *,
        model: str,
        command: list[str] | None = None,
    ) -> None:
        self.name = name
        self.model = model
        self.command = list(command) if command is not None else ["claude"]

    def argv(self, role: str) -> list[str]:
        args = [
            "-p",
            "--output-format",
            "json",
            "--no-session-persistence",
            "--model",
            self.model,
        ]
        if role == RoleKind.LEAN.value:
            args.extend(["--allowedTools", LEAN_ALLOWED_TOOLS])
        else:
            args.extend(["--tools", ""])
        return args

    def run(self, prompt: str, *, role: str, cwd: Path, timeout_s: float) -> AdapterResult:
        proc = run_process(
            [*self.command, *self.argv(role)],
            cwd=cwd,
            stdin_text=prompt,
            timeout_s=timeout_s,
            env=worker_env(),
        )
        return parse_result(proc, default_model=self.model)
