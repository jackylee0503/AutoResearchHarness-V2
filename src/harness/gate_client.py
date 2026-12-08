"""Client for the external harness-gate CLI (implementation plan §3.1).

The two repos never import each other: the runner calls `<gate> verify-leaf ...` as a subprocess
and trusts only the exit code and the JSON on stdout. Exit codes: 0 PASS, 1 FAIL, 2 VIOLATION,
3 INFRA_ERROR. A verdict that disagrees with its exit code is itself an infra error, since it
means the gate is broken or something is impersonating it.

TODO(Phase 3): check the gate repo is clean and its sha matches run_config.gate_sha before and
after each call.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from enum import StrEnum
from pathlib import Path
from typing import Any

from harness.core.proc import run_process


class GateInfraError(RuntimeError):
    """The gate could not judge (timeout, crash, malformed output). The run must abort."""


class GateResult(StrEnum):
    PASS = "PASS"
    FAIL = "FAIL"
    VIOLATION = "VIOLATION"


_EXIT_TO_RESULT = {0: GateResult.PASS, 1: GateResult.FAIL, 2: GateResult.VIOLATION}


@dataclass(frozen=True)
class GateVerdict:
    result: GateResult
    gate_sha: str
    lean_version: str
    checks: dict[str, Any]
    violations: list[str]
    errors: list[str]
    raw_log: str


def parse_verdict(returncode: int | None, stdout: str, stderr: str) -> GateVerdict:
    raw_log = f"exit={returncode}\n--- stdout\n{stdout}\n--- stderr\n{stderr}\n"
    if returncode is None:
        raise GateInfraError("gate timed out")
    if returncode not in _EXIT_TO_RESULT:
        raise GateInfraError(f"gate exit {returncode}: {stderr.strip()[:500]}")
    try:
        data = json.loads(stdout)
    except json.JSONDecodeError as exc:
        raise GateInfraError(f"gate stdout is not JSON: {exc}") from exc
    if not isinstance(data, dict):
        raise GateInfraError("gate stdout must be a JSON object")
    expected = _EXIT_TO_RESULT[returncode]
    if data.get("verdict") != expected.value:
        raise GateInfraError(f"gate verdict {data.get('verdict')!r} disagrees with exit code {returncode}")
    for key, kind in (("gate_sha", str), ("lean_version", str), ("checks", dict),
                      ("violations", list), ("errors", list)):
        if not isinstance(data.get(key), kind):
            raise GateInfraError(f"gate output field {key!r} missing or not {kind.__name__}")
    return GateVerdict(
        result=expected,
        gate_sha=data["gate_sha"],
        lean_version=data["lean_version"],
        checks=data["checks"],
        violations=[str(v) for v in data["violations"]],
        errors=[str(e) for e in data["errors"]],
        raw_log=raw_log,
    )


class GateClient:
    def __init__(
        self,
        argv_prefix: list[str],
        *,
        timeout_s: float = 1800.0,
        gate_repo: Path | None = None,
        expected_sha: str | None = None,
    ) -> None:
        if not argv_prefix:
            raise ValueError("gate command must not be empty")
        self.argv_prefix = list(argv_prefix)
        self.timeout_s = timeout_s
        self.gate_repo = gate_repo
        self.expected_sha = expected_sha

    def _check_gate_repo(self, phase: str) -> None:
        if self.gate_repo is None:
            return
        if not self.gate_repo.is_dir():
            raise GateInfraError(f"gate repo missing ({phase}): {self.gate_repo}")
        if not self.expected_sha:
            raise GateInfraError(f"expected_sha must be set when gate_repo is configured ({phase})")
        head = run_process(["git", "-C", str(self.gate_repo), "rev-parse", "HEAD"], timeout_s=30.0)
        if head.returncode != 0:
            raise GateInfraError(f"failed to read gate repo HEAD ({phase}): {head.stderr.strip()}")
        actual_sha = head.stdout.strip()
        if actual_sha != self.expected_sha:
            raise GateInfraError(
                f"gate repo HEAD {actual_sha!r} != expected {self.expected_sha!r} ({phase})"
            )
        status = run_process(["git", "-C", str(self.gate_repo), "status", "--porcelain"], timeout_s=30.0)
        if status.returncode != 0:
            raise GateInfraError(f"failed to check gate repo status ({phase}): {status.stderr.strip()}")
        if status.stdout.strip():
            raise GateInfraError(f"gate repo is dirty ({phase}): {status.stdout.strip()[:200]}")

    def _invoke(self, argv: list[str]) -> GateVerdict:
        self._check_gate_repo("before call")
        res = run_process(argv, timeout_s=self.timeout_s)
        self._check_gate_repo("after call")
        verdict = parse_verdict(res.returncode, res.stdout, res.stderr)
        if self.expected_sha is not None and verdict.gate_sha != self.expected_sha:
            raise GateInfraError(
                f"verdict gate_sha {verdict.gate_sha!r} != expected {self.expected_sha!r}"
            )
        return verdict

    def verify_leaf(
        self,
        *,
        lean_proj: Path,
        run_dir: Path,
        pid: str,
        node: str,
        stmt_file: Path,
        attempt: str,
    ) -> GateVerdict:
        argv = [
            *self.argv_prefix, "verify-leaf",
            "--lean-proj", str(lean_proj),
            "--run-dir", str(run_dir),
            "--pid", pid,
            "--node", node,
            "--stmt-file", str(stmt_file),
            "--attempt", attempt,
        ]
        return self._invoke(argv)

    def verify_root(
        self,
        *,
        lean_proj: Path,
        run_dir: Path,
        pid: str,
        node: str,
        side: str,
        attempt: str,
    ) -> GateVerdict:
        argv = [
            *self.argv_prefix, "verify-root",
            "--lean-proj", str(lean_proj),
            "--run-dir", str(run_dir),
            "--pid", pid,
            "--node", node,
            "--side", side,
            "--attempt", attempt,
        ]
        return self._invoke(argv)
