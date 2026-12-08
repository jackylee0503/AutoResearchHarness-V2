"""Shared builders for the Phase 5 tests: mock scenarios, the control-group run, git helpers."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path

from test_e2e_mock_cycle import (
    ATTEMPT,
    GOOD_PROOF,
    SPLIT_TARGET,
    base_script,
    make_runner,
    split_script,
)

from harness.runner import Runner

REPO_ROOT = Path(__file__).resolve().parents[1]
CONTROL = Path(__file__).parent / "fixtures" / "control"
SORRY_PROOF = "theorem target (a b : Nat) : a + b = b + a := sorry\n"
NEG_PROOF = "theorem not_target : ¬ (∀ n : Nat, n + 1 = n) := fun h => Nat.succ_ne_self 0 (h 0)\n"


# ---------------------------------------------------------------- scenarios (all mock, zero paid calls)

def _solved(tmp: Path, **kw) -> Runner:
    return make_runner(tmp, base_script(), **kw)


def _retry(tmp: Path, **kw) -> Runner:
    script = base_script()
    script["lean"] = [{"writes": {ATTEMPT: SORRY_PROOF}}, {"writes": {ATTEMPT: GOOD_PROOF}}]
    return make_runner(tmp, script, **kw)


def _split(tmp: Path, **kw) -> Runner:
    return make_runner(tmp, split_script(), problems={"P1/Target.lean": SPLIT_TARGET,
                                                      "P1/informal.md": "p→q→r chains"}, **kw)


def _partial(tmp: Path, **kw) -> Runner:
    script = split_script()
    script["lean"] = [script["lean"][0], {"writes": {"Work/P1.n2/Attempt.lean": "sorry"}}]
    return make_runner(tmp, script, max_no_progress_cycles=4,
                       problems={"P1/Target.lean": SPLIT_TARGET}, **kw)


def _disproved(tmp: Path, **kw) -> Runner:
    script = base_script()
    script["scheduler"] = [{"stdout": {"action": "PAPER", "pid": "P1", "node": "P1.neg"}}]
    script["lean"] = [{"writes": {"Work/P1.neg/Attempt.lean": NEG_PROOF}}]
    return make_runner(tmp, script, problems={
        "P1/Target.lean": "theorem target : ∀ n : Nat, n + 1 = n := sorry\n",
        "P1/Negation.lean": "theorem not_target : ¬ (∀ n : Nat, n + 1 = n) := sorry\n",
    }, **kw)


def _write_outside(tmp: Path, **kw) -> Runner:
    script = base_script()
    script["lean"] = [{"writes": {ATTEMPT: GOOD_PROOF, "Library/Locked.lean": "axiom cheat : False\n"}}]
    return make_runner(tmp, script, max_lean_attempts=1, **kw)


def _control(tmp: Path, **kw) -> Runner:
    problems = {p.relative_to(CONTROL / "problems").as_posix(): p.read_text(encoding="utf-8")
                for p in (CONTROL / "problems").rglob("*") if p.is_file()}
    script = json.loads((CONTROL / "script.json").read_text(encoding="utf-8"))
    return make_runner(tmp, script, problems=problems, **kw)


SCENARIOS: dict[str, Callable[..., Runner]] = {
    "solved": _solved,
    "retry": _retry,
    "split": _split,
    "partial": _partial,
    "disproved": _disproved,
    "write_outside": _write_outside,
    "control": _control,
}
EXPECTED = {
    "solved": {"P1": "SOLVED"}, "retry": {"P1": "SOLVED"}, "split": {"P1": "SOLVED"},
    "partial": {"P1": "PARTIAL"}, "disproved": {"P1": "DISPROVED"}, "write_outside": {"P1": "FAILED"},
    "control": json.loads((CONTROL / "expected.json").read_text(encoding="utf-8")),
}


def with_committer(runner: Runner, committer) -> Runner:
    """Same runner, rebuilt with the Phase 5 `committer=` hook."""
    return Runner(runner.cfg, runner.caller.router, runner.gate, runner.checker, committer=committer)


# ---------------------------------------------------------------- git

def git(repo: Path, *args: str, check: bool = True) -> str:
    env = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
    res = subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True, env=env, check=False)
    if check and res.returncode != 0:
        raise AssertionError(f"git {' '.join(args)} failed: {res.stderr}")
    return res.stdout.strip()


def init_repo(path: Path, *, bare: bool = False) -> Path:
    path.mkdir(parents=True, exist_ok=True)
    git(path, "init", "-q", *(["--bare"] if bare else []), "-b", "main")
    if not bare:
        git(path, "-c", "user.name=t", "-c", "user.email=t@invalid", "commit", "-q", "--allow-empty",
            "-m", "workspace init")
    return path


# ---------------------------------------------------------------- CLI subprocess

def harness_cli(*args: str, timeout: float = 120.0, cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
    """Run `python -m harness.cli ...` unattended: no stdin, no tty, hard timeout."""
    env = {**os.environ, "PYTHONPATH": str(REPO_ROOT / "src")}
    return subprocess.run([sys.executable, "-m", "harness.cli", *args], stdin=subprocess.DEVNULL,
                          capture_output=True, text=True, timeout=timeout, env=env, cwd=cwd, check=False)


def copy_control_run_dir(dst: Path) -> Path:
    """runs/<id>/problems/ from the control fixture, ready for `harness run`."""
    shutil.copytree(CONTROL / "problems", dst / "problems")
    return dst
