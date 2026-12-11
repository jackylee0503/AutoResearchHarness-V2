"""Stand-in for harness-gate that honours the CLI contract (plan §3.1) without Lean.

It exists so the runner can be built and tested end to end before the real gate (Phase 3).
Its judgement is a crude text check and proves nothing:
    attempt missing                      → FAIL
    custom `axiom` declared              → VIOLATION (axiom smuggling)
    contains `sorry` / `admit`           → FAIL
    statement header differs from stmt   → FAIL
    otherwise                            → PASS

Usage: python -m harness.testing.fake_gate verify-leaf --lean-proj ... --attempt Work/<node>/Attempt.lean
       python -m harness.testing.fake_gate verify-root ... --side target|negation  (roots: locked
       Target/Negation.lean is the statement; target side reports whether NonVacuity.lean exists)
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

EXIT = {"PASS": 0, "FAIL": 1, "VIOLATION": 2}


def _normalize(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip()


def judge(stmt: str, attempt_text: str | None) -> tuple[str, list[str], list[str]]:
    if attempt_text is None:
        return "FAIL", ["attempt file missing"], []
    if re.search(r"^\s*axiom\s", attempt_text, re.MULTILINE):
        return "VIOLATION", [], ["custom axiom declared"]
    if re.search(r"\b(sorry|admit)\b", attempt_text):
        return "FAIL", ["declaration uses 'sorry'"], []
    decls = list(re.finditer(r"^(?:theorem|lemma)\s", stmt, re.MULTILINE))
    target = stmt[decls[-1].start():] if decls else stmt
    header = _normalize(target.split(":=", 1)[0])
    if header not in _normalize(attempt_text):
        return "FAIL", [f"statement mismatch: expected `{header}`"], []
    return "PASS", [], []


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="fake_gate")
    sub = parser.add_subparsers(dest="cmd", required=True)
    leaf = sub.add_parser("verify-leaf")
    for flag in ("--lean-proj", "--run-dir", "--pid", "--node", "--stmt-file", "--attempt"):
        leaf.add_argument(flag, required=True)
    root = sub.add_parser("verify-root")
    for flag in ("--lean-proj", "--run-dir", "--pid", "--node", "--attempt"):
        root.add_argument(flag, required=True)
    root.add_argument("--side", required=True, choices=["target", "negation"])
    args = parser.parse_args(argv)

    checks: dict[str, object] = {"fake": True}
    if args.cmd == "verify-root":
        pdir = Path(args.run_dir) / "problems" / args.pid
        stmt = (pdir / ("Target.lean" if args.side == "target" else "Negation.lean")).read_text(encoding="utf-8")
    else:
        stmt = Path(args.stmt_file).read_text(encoding="utf-8")
    attempt_path = Path(args.lean_proj) / args.attempt
    attempt_text = attempt_path.read_text(encoding="utf-8") if attempt_path.is_file() else None
    verdict, errors, violations = judge(stmt, attempt_text)
    if verdict == "PASS" and args.cmd == "verify-root" and args.side == "target":
        # Records only whether the file is there (mock fixtures often omit it); the real
        # gate compiles NonVacuity.lean and fails the root when it does not check.
        checks["non_vacuity"] = (pdir / "NonVacuity.lean").is_file()
    checks["lint_clean"] = verdict == "PASS"

    print(json.dumps({
        "verdict": verdict,
        "gate_sha": "fake-gate",
        "lean_version": "none",
        "checks": checks,
        "violations": violations,
        "errors": errors,
    }))
    return EXIT[verdict]


if __name__ == "__main__":
    sys.exit(main())
