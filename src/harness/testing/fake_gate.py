"""Stand-in for harness-gate that honours the CLI contract (plan §3.1) without Lean.

It exists so the runner can be built and tested end to end before the real gate (Phase 3).
Its judgement is a crude text check and proves nothing:
    attempt missing                      → FAIL
    custom `axiom` declared              → VIOLATION (axiom smuggling)
    contains `sorry` / `admit`           → FAIL
    statement header differs from stmt   → FAIL
    otherwise                            → PASS

Usage: python -m harness.testing.fake_gate verify-leaf --lean-proj ... --attempt Work/<node>/Attempt.lean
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
    args = parser.parse_args(argv)

    stmt = Path(args.stmt_file).read_text(encoding="utf-8")
    attempt_path = Path(args.lean_proj) / args.attempt
    attempt_text = attempt_path.read_text(encoding="utf-8") if attempt_path.is_file() else None
    verdict, errors, violations = judge(stmt, attempt_text)

    print(json.dumps({
        "verdict": verdict,
        "gate_sha": "fake-gate",
        "lean_version": "none",
        "checks": {"fake": True, "lint_clean": verdict == "PASS"},
        "violations": violations,
        "errors": errors,
    }))
    return EXIT[verdict]


if __name__ == "__main__":
    sys.exit(main())
