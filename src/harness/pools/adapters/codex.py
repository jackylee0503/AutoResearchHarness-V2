"""OpenAI Codex CLI adapter (`codex exec --json --model <model> -`).

Exact JSON schema will be refined once a real `codex` sample is captured in
`tests/fixtures/cli/codex_*.json` (Phase 0 leftover). Until then, `parse_result`
handles JSON / JSONL outputs conservatively: tokens are only populated when
explicitly reported by the CLI (never estimated), timeouts return `TIMEOUT`,
and 429 / rate-limit errors return `RATE_LIMITED`.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

from harness.core.proc import ProcessResult, run_process
from harness.core.schemas import CallExit, RoleKind, TokenUsage
from harness.pools.adapters.base import NULL_TOKENS, AdapterResult, combine_raw_log

_RATE_LIMIT_PATTERNS = (
    re.compile(r"rate[_\s-]?limit", re.IGNORECASE),
    re.compile(r"usage limit", re.IGNORECASE),
    re.compile(r"\b429\b"),
    re.compile(r"too many requests", re.IGNORECASE),
)


def _extract_tokens(usage: Any) -> TokenUsage:
    if not isinstance(usage, dict):
        return NULL_TOKENS
    raw_in = usage.get("input_tokens")
    cache_write = usage.get("cache_write_input_tokens")
    if isinstance(raw_in, int) or isinstance(cache_write, int):
        inp: int | None = (raw_in if isinstance(raw_in, int) else 0) + (
            cache_write if isinstance(cache_write, int) else 0
        )
    else:
        inp = None
    cached = usage.get("cached_input_tokens")
    out = usage.get("output_tokens")
    reasoning = usage.get("reasoning_output_tokens")
    if reasoning is None:
        reasoning = usage.get("reasoning_tokens")
    if all(v is None for v in (inp, cached, out, reasoning)):
        return NULL_TOKENS
    return TokenUsage(
        input=inp,
        cached_input=cached if isinstance(cached, int) else None,
        output=out if isinstance(out, int) else None,
        reasoning=reasoning if isinstance(reasoning, int) else None,
        source="cli_reported",
    )


def _parse_json_or_jsonl(text: str) -> list[dict[str, Any]]:
    stripped = text.strip()
    if not stripped:
        return []
    try:
        obj = json.loads(stripped)
        if isinstance(obj, dict):
            return [obj]
        return []
    except json.JSONDecodeError:
        pass
    events: list[dict[str, Any]] = []
    for line in stripped.splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError:
            return []
        if isinstance(obj, dict):
            events.append(obj)
    return events


def parse_result(proc: ProcessResult, *, default_model: str = "") -> AdapterResult:
    raw_log = combine_raw_log(proc)
    if proc.timed_out:
        return AdapterResult(
            stdout="", exit_kind=CallExit.TIMEOUT, tokens=NULL_TOKENS, raw_log=raw_log, model=default_model
        )

    events = _parse_json_or_jsonl(proc.stdout)
    is_rate_limited = proc.returncode != 0 and any(pat.search(raw_log) for pat in _RATE_LIMIT_PATTERNS)

    if not events:
        exit_kind = CallExit.RATE_LIMITED if is_rate_limited else CallExit.SCHEMA_ERROR
        return AdapterResult(
            stdout="", exit_kind=exit_kind, tokens=NULL_TOKENS, raw_log=raw_log, model=default_model
        )

    tokens = NULL_TOKENS
    model = default_model
    messages: list[str] = []
    has_error = False

    for ev in events:
        if isinstance(ev.get("model"), str) and ev["model"]:
            model = ev["model"]
        if isinstance(ev.get("usage"), dict):
            tokens = _extract_tokens(ev["usage"])
        if ev.get("is_error") or ev.get("type") in ("error", "turn.failed"):
            has_error = True
        # Common text shapes across JSON / JSONL responses
        if isinstance(ev.get("result"), str):
            messages.append(ev["result"])
        elif isinstance(ev.get("text"), str):
            messages.append(ev["text"])
        elif isinstance(ev.get("item"), dict):
            item = ev["item"]
            if item.get("type") == "agent_message" and isinstance(item.get("text"), str):
                messages.append(item["text"])

    if (has_error or proc.returncode != 0) and any(pat.search(raw_log) for pat in _RATE_LIMIT_PATTERNS):
        exit_kind = CallExit.RATE_LIMITED
    elif has_error or proc.returncode != 0:
        exit_kind = CallExit.SCHEMA_ERROR
    else:
        exit_kind = CallExit.OK

    stdout = messages[-1] if messages else ""
    return AdapterResult(
        stdout=stdout, exit_kind=exit_kind, tokens=tokens, raw_log=raw_log, model=model
    )


class CodexAdapter:
    def __init__(
        self,
        name: str,
        *,
        model: str,
        command: list[str] | None = None,
    ) -> None:
        self.name = name
        self.model = model
        self.command = list(command) if command is not None else ["codex"]

    def argv(self, role: str) -> list[str]:
        sandbox = "workspace-write" if role == RoleKind.LEAN.value else "read-only"
        return [
            "-a",
            "never",
            "exec",
            "--json",
            "--skip-git-repo-check",
            "--sandbox",
            sandbox,
            "--model",
            self.model,
            "-",
        ]

    def run(self, prompt: str, *, role: str, cwd: Path, timeout_s: float) -> AdapterResult:
        proc = run_process(
            [*self.command, *self.argv(role)],
            cwd=cwd,
            stdin_text=prompt,
            timeout_s=timeout_s,
        )
        return parse_result(proc, default_model=self.model)
