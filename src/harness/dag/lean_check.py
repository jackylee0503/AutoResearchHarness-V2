"""Typecheck a Lean source string and report errors and `sorry` locations.

`LeanFileChecker` runs the real toolchain (`lake env lean` inside the Lean project, or plain
`lean` when the project has no lakefile). `FakeLeanChecker` is a text-level stand-in for tests
that cannot assume Lean is installed.

This checks structure the runner itself built (split skeletons, tree assembly). It is not the
gate: proofs are judged by harness-gate only.
"""

from __future__ import annotations

import re
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Protocol

from harness.core.proc import run_process
from harness.dag.lean_text import DECL_RE

_DIAG = re.compile(r"^.*?:(?P<line>\d+):(?P<col>\d+): (?P<sev>error|warning)(?:\([^)]*\))?: (?P<msg>.*)$")
_SORRY_MSG = re.compile(r"declaration uses .sorry.")


@dataclass(frozen=True)
class LeanCheckResult:
    errors: list[str]
    sorry_lines: list[int]  # 1-based lines Lean reported "declaration uses sorry" at
    raw: str

    @property
    def ok(self) -> bool:
        return not self.errors


class LeanChecker(Protocol):
    def check(self, source: str) -> LeanCheckResult: ...


def parse_diagnostics(output: str) -> tuple[list[str], list[int]]:
    errors: list[str] = []
    sorry_lines: list[int] = []
    for line in output.splitlines():
        m = _DIAG.match(line)
        if m is None:
            continue
        if m["sev"] == "error":
            errors.append(f"line {m['line']}: {m['msg']}")
        elif _SORRY_MSG.search(m["msg"]):
            sorry_lines.append(int(m["line"]))
    return errors, sorry_lines


class LeanFileChecker:
    def __init__(self, lean_proj: Path, *, timeout_s: float = 900.0) -> None:
        self.lean_proj = lean_proj
        self.timeout_s = timeout_s

    def check(self, source: str) -> LeanCheckResult:
        has_lake = any((self.lean_proj / f).is_file() for f in ("lakefile.toml", "lakefile.lean"))
        with tempfile.TemporaryDirectory(prefix="harness-assembly-") as tmp:
            path = Path(tmp) / "Assembly.lean"
            path.write_text(source, encoding="utf-8")
            argv = ["lake", "env", "lean", str(path)] if has_lake else ["lean", str(path)]
            res = run_process(argv, cwd=self.lean_proj, timeout_s=self.timeout_s)
        raw = f"exit={res.returncode}\n{res.stdout}\n{res.stderr}"
        if res.timed_out:
            return LeanCheckResult(errors=["lean timed out"], sorry_lines=[], raw=raw)
        errors, sorry_lines = parse_diagnostics(res.stdout + "\n" + res.stderr)
        if res.returncode != 0 and not errors:
            errors = [f"lean exited {res.returncode}: {res.stderr.strip()[-500:]}"]
        return LeanCheckResult(errors=errors, sorry_lines=sorry_lines, raw=raw)


class FakeLeanChecker:
    """Errors on any line containing FAKE_ERROR; reports a sorry warning on the name line of every
    declaration whose text contains `sorry` (where real Lean puts it)."""

    def check(self, source: str) -> LeanCheckResult:
        lines = source.splitlines()
        errors = [f"line {i}: fake error" for i, text in enumerate(lines, 1) if "FAKE_ERROR" in text]
        starts = [m for m in DECL_RE.finditer(source)]
        sorry_lines: list[int] = []
        for i, m in enumerate(starts):
            end = starts[i + 1].start() if i + 1 < len(starts) else len(source)
            if re.search(r"\bsorry\b", source[m.start():end]):
                sorry_lines.append(source[: m.start("name")].count("\n") + 1)
        return LeanCheckResult(errors=errors, sorry_lines=sorry_lines, raw="fake")
