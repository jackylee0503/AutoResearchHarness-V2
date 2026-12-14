"""Runner-owned agent invocation: archive prompt/output, log the call, record schema violations.

Roles receive `AgentCaller.bind(...)` as their `AgentCall`, so every call goes through one place
that writes calls.jsonl (§7.1) and violations.jsonl (§7.3). Non-Lean roles run in a fresh empty
temp dir; the Lean agent runs in lean_proj.
"""

from __future__ import annotations

import json
import tempfile
import threading
import time
from collections.abc import Callable
from datetime import UTC, datetime
from pathlib import Path
from typing import Any, TypeVar

from harness.core.hashing import canonical_sha256
from harness.core.schemas import (
    CallExit,
    CallLog,
    InputLayer,
    InstructionRef,
    OutputRef,
    RoleKind,
    SchemaViolationError,
    ViolationKind,
    ViolationRecord,
)
from harness.memory.archive import ArchiveStore, load_prompt_template
from harness.pools.router import NoPoolAvailable, Router
from harness.roles.common import AgentCall, AgentCallError

T = TypeVar("T")


def utc_now() -> str:
    return datetime.now(UTC).isoformat()


def render_prompt(template: str, input_layer: InputLayer, payload: dict[str, Any]) -> str:
    body = json.dumps(payload, indent=2, ensure_ascii=False, sort_keys=True)
    return f"{template.rstrip()}\n\n## INPUT ({input_layer.value})\n\n```json\n{body}\n```\n"


class AgentCaller:
    def __init__(
        self,
        *,
        run_id: str,
        harness_sha: str,
        archive: ArchiveStore,
        router: Router,
        prompts_dir: Path,
        lean_proj: Path,
        timeout_s: float = 1800.0,
        pool_wait_max_s: float = 0.0,
        sleep: Callable[[float], None] = time.sleep,
    ) -> None:
        self.run_id = run_id
        self.harness_sha = harness_sha
        self.archive = archive
        self.router = router
        self.prompts_dir = prompts_dir
        self.lean_proj = lean_proj
        self.timeout_s = timeout_s
        # How long one call may sit waiting for a cooling pool before giving up (0 = never wait).
        self.pool_wait_max_s = pool_wait_max_s
        self._sleep = sleep
        self.last_call_id: str | None = None
        self._active_lock = threading.Lock()
        self._active_calls: dict[str, dict[str, Any]] = {}
        self._active_path = archive.run_dir / "dram" / "active_calls.json"

    def _sync_active_calls(self) -> None:
        try:
            self._active_path.parent.mkdir(parents=True, exist_ok=True)
            payload = sorted(self._active_calls.values(), key=lambda x: x["started_at"])
            tmp = self._active_path.with_suffix(".json.tmp")
            tmp.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            tmp.replace(self._active_path)
        except OSError:
            pass

    def _mark_active(self, call_id: str, info: dict[str, Any]) -> None:
        with self._active_lock:
            self._active_calls[call_id] = info
            self._sync_active_calls()

    def _clear_active(self, call_id: str) -> None:
        with self._active_lock:
            self._active_calls.pop(call_id, None)
            self._sync_active_calls()

    def bind(self, *, cycle: int, pid: str, node: str) -> AgentCall:
        def call(role: RoleKind, template_id: str, input_layer: InputLayer,
                 payload: dict[str, Any], parse: Callable[[str], T]) -> T:
            return self._call(cycle, pid, node, role, template_id, input_layer, payload, parse)

        return call  # type: ignore[return-value]

    def _call(self, cycle: int, pid: str, node: str, role: RoleKind, template_id: str,
              input_layer: InputLayer, payload: dict[str, Any], parse: Callable[[str], T]) -> T:
        template, template_sha = load_prompt_template(self.prompts_dir, template_id)
        prompt = render_prompt(template, input_layer, payload)
        input_sha = canonical_sha256(payload)

        waited = 0.0
        while True:
            try:
                pool, adapter = self.router.adapter_for(role)
            except NoPoolAvailable as exc:
                # Every candidate is cooling down. Sleep until the earliest one is due instead of
                # burning the cycle: an idle runner ends the run after 10 no-op cycles.
                if exc.wait_s is None or waited >= self.pool_wait_max_s:
                    raise
                nap = min(max(exc.wait_s, 1.0) + 1.0, self.pool_wait_max_s - waited)
                self._sleep(nap)
                waited += nap
                continue
            call_id = self.archive.next_call_id()
            self.last_call_id = call_id
            prompt_path, prompt_sha = self.archive.write_call_prompt(call_id, prompt)

            started_at, t0 = utc_now(), time.monotonic()
            self._mark_active(call_id, {
                "call_id": call_id,
                "cycle": cycle,
                "pid": pid,
                "node": node,
                "role": role.value,
                "template_id": template_id,
                "pool": pool,
                "model": getattr(adapter, "model", ""),
                "started_at": started_at,
            })
            try:
                if role == RoleKind.LEAN:
                    result = adapter.run(prompt, role=role.value, cwd=self.lean_proj, timeout_s=self.timeout_s)
                else:
                    with tempfile.TemporaryDirectory(prefix="harness-agent-") as tmp:
                        result = adapter.run(prompt, role=role.value, cwd=Path(tmp), timeout_s=self.timeout_s)
            finally:
                self._clear_active(call_id)
            duration = time.monotonic() - t0
            out_path, out_sha = self.archive.write_call_output(call_id, result.stdout)
            self.archive.write_call_raw(call_id, result.raw_log)

            exit_kind, parsed, error = result.exit_kind, None, None
            if exit_kind == CallExit.OK:
                self.router.report_ok(pool)
                try:
                    parsed = parse(result.stdout)
                except SchemaViolationError as exc:
                    exit_kind, error = CallExit.SCHEMA_ERROR, exc
            elif exit_kind == CallExit.RATE_LIMITED:
                self.router.report_rate_limited(pool, retry_after_s=result.retry_after_s)

            self.archive.append_call_log(CallLog(
                call_id=call_id, run_id=self.run_id, harness_sha=self.harness_sha,
                cycle=cycle, pid=pid, node=node, role=role, pool=pool, model=result.model,
                model_params={}, started_at=started_at, ended_at=utc_now(), duration_s=duration,
                tokens=result.tokens,
                instruction=InstructionRef(template_id=template_id, template_sha=template_sha,
                                           prompt_sha=prompt_sha, prompt_path=prompt_path),
                input_layer=input_layer, input_sha=input_sha,
                output=OutputRef(path=out_path, sha=out_sha, schema_valid=exit_kind == CallExit.OK),
                exit=exit_kind,
            ))
            if exit_kind == CallExit.RATE_LIMITED:
                continue
            if result.exit_kind == CallExit.SCHEMA_ERROR and self.router.report_hard_failure(pool):
                continue  # pool is down; same prompt on the next candidate
            if error is not None:
                self.archive.append_violation(ViolationRecord(
                    ts=utc_now(), call_id=call_id, role=role.value,
                    kind=ViolationKind.SCHEMA, detail=str(error),
                ))
            if exit_kind != CallExit.OK:
                raise AgentCallError(call_id, exit_kind.value, str(error) if error else "agent call failed")
            return parsed  # type: ignore[return-value]
