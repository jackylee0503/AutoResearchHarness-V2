"""Gemini / Antigravity (`agy`) CLI adapter.

Exact JSON schema will be refined once a real `agy`/`gemini` sample is captured in
`tests/fixtures/cli/gemini_*.json` (Phase 0 leftover). Until then, `parse_result`
handles JSON outputs conservatively: tokens are only populated when explicitly
reported by the CLI (never estimated), timeouts return `TIMEOUT`, and 429 /
rate-limit / resource-exhausted errors return `RATE_LIMITED`.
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
    re.compile(r"resource[_\s-]?exhausted", re.IGNORECASE),
    re.compile(r"quota exceeded", re.IGNORECASE),
    re.compile(r"usage limit", re.IGNORECASE),
    re.compile(r"\b429\b"),
    re.compile(r"too many requests", re.IGNORECASE),
)


def _extract_tokens(data: dict[str, Any]) -> TokenUsage:
    usage = data.get("usage")
    if isinstance(usage, dict):
        inp = usage.get("input_tokens")
        cached = usage.get("cache_read_tokens")
        if cached is None:
            cached = usage.get("cached_input_tokens")
        out = usage.get("output_tokens")
        reasoning = usage.get("thinking_tokens")
        if reasoning is None:
            reasoning = usage.get("reasoning_tokens")
        if any(isinstance(v, int) for v in (inp, cached, out, reasoning)):
            return TokenUsage(
                input=inp if isinstance(inp, int) else None,
                cached_input=cached if isinstance(cached, int) else None,
                output=out if isinstance(out, int) else None,
                reasoning=reasoning if isinstance(reasoning, int) else None,
                source="cli_reported",
            )
    stats = data.get("stats")
    if isinstance(stats, dict) and isinstance(stats.get("models"), dict) and stats["models"]:
        first = next(iter(stats["models"].values()))
        toks = first.get("tokens") if isinstance(first, dict) else None
        if isinstance(toks, dict):
            inp = toks.get("prompt")
            cached = toks.get("cached")
            out = toks.get("candidates")
            reasoning = toks.get("thoughts")
            if any(isinstance(v, int) for v in (inp, cached, out, reasoning)):
                return TokenUsage(
                    input=inp if isinstance(inp, int) else None,
                    cached_input=cached if isinstance(cached, int) else None,
                    output=out if isinstance(out, int) else None,
                    reasoning=reasoning if isinstance(reasoning, int) else None,
                    source="cli_reported",
                )
    return NULL_TOKENS


def _extract_model(data: dict[str, Any]) -> str:
    if isinstance(data.get("model"), str) and data["model"]:
        return data["model"]
    stats = data.get("stats")
    if isinstance(stats, dict) and isinstance(stats.get("models"), dict) and stats["models"]:
        return str(next(iter(stats["models"])))
    return ""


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
        if proc.returncode != 0 and any(pat.search(raw_log) for pat in _RATE_LIMIT_PATTERNS):
            exit_kind = CallExit.RATE_LIMITED
        else:
            exit_kind = CallExit.SCHEMA_ERROR
        return AdapterResult(
            stdout="", exit_kind=exit_kind, tokens=NULL_TOKENS, raw_log=raw_log, model=default_model
        )

    model = _extract_model(parsed) or default_model
    tokens = _extract_tokens(parsed)
    response = parsed.get("response")
    if not isinstance(response, str):
        response = parsed.get("result") if isinstance(parsed.get("result"), str) else ""

    has_error = bool(
        parsed.get("error")
        or parsed.get("is_error")
        or parsed.get("status") == "ERROR"
    )
    silent_empty = (
        not has_error
        and proc.returncode == 0
        and not response.strip()
        and (
            "run ended with no output and no recorded error" in raw_log.lower()
            or (
                isinstance(parsed.get("usage"), dict)
                and parsed["usage"].get("total_tokens") == 0
            )
        )
    )
    if (
        ((has_error or proc.returncode != 0) and any(pat.search(raw_log) for pat in _RATE_LIMIT_PATTERNS))
        or silent_empty
    ):
        exit_kind = CallExit.RATE_LIMITED
    elif has_error or proc.returncode != 0:
        exit_kind = CallExit.SCHEMA_ERROR
    else:
        exit_kind = CallExit.OK

    return AdapterResult(
        stdout=response, exit_kind=exit_kind, tokens=tokens, raw_log=raw_log, model=model
    )


class GeminiAdapter:
    def __init__(
        self,
        name: str,
        *,
        model: str,
        command: list[str] | None = None,
    ) -> None:
        self.name = name
        self.model = model
        self.command = list(command) if command is not None else ["agy"]

    def argv(self, role: str) -> list[str]:
        args = ["--output-format", "json", "--model", self.model, "--disable-slash-commands"]
        if role == RoleKind.LEAN.value:
            args.extend(["--dangerously-skip-permissions", "--sandbox"])
        return args

    def run(self, prompt: str, *, role: str, cwd: Path, timeout_s: float) -> AdapterResult:
        proc = run_process(
            [*self.command, *self.argv(role), f"--print={prompt}"],
            cwd=cwd,
            timeout_s=timeout_s,
        )
        return parse_result(proc, default_model=self.model)
