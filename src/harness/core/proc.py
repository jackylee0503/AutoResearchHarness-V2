"""Subprocess execution with hard timeouts that kill the whole process group.

CLI agents and `lake build` spawn children of their own. Killing only the direct child on
timeout leaves orphans holding CPU and file locks, so every external process runs in its
own session and the whole group is terminated on timeout.
"""

from __future__ import annotations

import os
import signal
import subprocess
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class ProcessResult:
    returncode: int | None  # None means the process was killed after timing out
    stdout: str
    stderr: str

    @property
    def timed_out(self) -> bool:
        return self.returncode is None


def run_process(
    argv: list[str],
    *,
    cwd: Path | None = None,
    stdin_text: str | None = None,
    timeout_s: float,
    env: dict[str, str] | None = None,
) -> ProcessResult:
    proc = subprocess.Popen(
        argv,
        cwd=cwd,
        stdin=subprocess.PIPE if stdin_text is not None else subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=True,
        env=env,
    )
    try:
        out, err = proc.communicate(stdin_text, timeout=timeout_s)
        return ProcessResult(proc.returncode, out, err)
    except subprocess.TimeoutExpired:
        _kill_group(proc)
        out, err = proc.communicate()
        return ProcessResult(None, out or "", err or "")


def _kill_group(proc: subprocess.Popen[str]) -> None:
    try:
        os.killpg(proc.pid, signal.SIGTERM)
    except ProcessLookupError:
        return
    try:
        proc.wait(timeout=5)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
