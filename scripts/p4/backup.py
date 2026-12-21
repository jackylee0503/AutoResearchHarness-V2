#!/usr/bin/env python3
"""Commit and push the P4 tree and its Lean modules while no harness run is active.

One pass (run it from launchd or cron every few minutes):
  1. Skip if a `harness run` process is alive: the harness commits into the same workspace
     repo and does not survive a git lock collision.
  2. Bring the workspace's main up to its remote: fast-forward, or a merge commit when both
     sides moved (the harness commits runs/, this script commits p4/, so paths are disjoint).
     The working tree is never rewritten; only HEAD and the index move.
  3. Stage p4/ (the repo's .gitignore drops scratch copies and build output), refuse files over
     --max-mb, commit, push.
  4. Copy Library/P4/*.lean from the Lean checkout into the p4-lean repo, commit, push.
Every failure is logged and the pass ends; nothing here raises into a caller.
"""
from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

TRAILER = "\n\nCommitted by scripts/p4/backup.py"


def log(msg: str) -> None:
    print(f"{datetime.now(timezone.utc).isoformat(timespec='seconds')} {msg}", flush=True)


def git(repo: Path, *args: str, check: bool = True, timeout: float = 300) -> subprocess.CompletedProcess:
    res = subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True, timeout=timeout)
    if check and res.returncode != 0:
        raise RuntimeError(f"git {' '.join(args[:3])} failed: {(res.stderr or res.stdout).strip()[:400]}")
    return res


SHELLS = {"sh", "bash", "zsh", "dash", "fish"}


def is_harness_command(command: str) -> bool:
    """True for a harness run/init process or a run_unattended.sh launcher.

    A shell started with -c is never one, even when its script text names the
    harness: matching the whole command line with pgrep -f once mistook such
    a shell (a watcher waiting for the run to end) for the run itself, and
    every backup pass was skipped while it lived.
    """
    argv = command.split()
    if not argv:
        return False
    if os.path.basename(argv[0]) in SHELLS and len(argv) > 1 and argv[1] == "-c":
        return False
    for i, tok in enumerate(argv):
        if tok.endswith("run_unattended.sh"):
            return True
        if os.path.basename(tok) == "harness" and argv[i + 1:i + 3] in (["run", "--run-dir"], ["init", "--run-dir"]):
            return True
    return False


def harness_running() -> bool:
    out = subprocess.run(["ps", "-axo", "pid=,command="], capture_output=True, text=True, check=True).stdout
    for line in out.splitlines():
        pid, _, command = line.strip().partition(" ")
        if pid != str(os.getpid()) and is_harness_command(command):
            return True
    return False


def is_ancestor(repo: Path, a: str, b: str) -> bool:
    return git(repo, "merge-base", "--is-ancestor", a, b, check=False).returncode == 0


def sync_with_remote(repo: Path, remote: str, branch: str) -> None:
    git(repo, "fetch", "-q", remote, branch)
    local = git(repo, "rev-parse", "HEAD").stdout.strip()
    theirs = git(repo, "rev-parse", "FETCH_HEAD").stdout.strip()
    if is_ancestor(repo, theirs, local):
        return
    if is_ancestor(repo, local, theirs):
        new, how = theirs, "fast-forward"
    else:
        tree = git(repo, "merge-tree", "--write-tree", local, theirs, check=False)
        if tree.returncode != 0:
            raise RuntimeError(f"local and {remote}/{branch} conflict; resolve by hand")
        msg = f"merge {remote}/{branch} (harness runs and p4 tree){TRAILER}"
        new = git(repo, "commit-tree", tree.stdout.split()[0], "-p", local, "-p", theirs, "-m", msg).stdout.strip()
        how = "merge"
    git(repo, "update-ref", f"refs/heads/{branch}", new, local)  # fails if HEAD moved meanwhile
    git(repo, "reset", "-q")  # index := HEAD; working tree untouched
    git(repo, "checkout", "HEAD", "--", ".gitignore")  # ignore rules must match before staging
    log(f"workspace {how} {local[:8]} -> {new[:8]}")


def commit_and_push(repo: Path, paths: list[str], message: str, remote: str, branch: str, max_mb: float) -> None:
    git(repo, "add", "-A", "--", *paths)
    staged = git(repo, "diff", "--cached", "--name-only", "-z", "--", *paths).stdout.split("\0")
    big = [p for p in staged if p and (repo / p).is_file() and (repo / p).stat().st_size > max_mb * 1e6]
    if big:
        git(repo, "reset", "-q", "--", *big)
        log(f"left out {len(big)} file(s) over {max_mb} MB: {big[:3]}")
    if git(repo, "diff", "--cached", "--quiet", "--", *paths, check=False).returncode == 0:
        pushed = git(repo, "rev-list", "--count", f"{remote}/{branch}..HEAD", check=False)
        if pushed.returncode == 0 and pushed.stdout.strip() == "0":
            return
    else:
        git(repo, "commit", "-q", "-m", message + TRAILER, "--", *paths)
    res = git(repo, "push", "-q", remote, f"HEAD:refs/heads/{branch}", check=False)
    if res.returncode != 0:
        raise RuntimeError(f"push {repo.name} failed: {(res.stderr or res.stdout).strip()[:300]}")
    log(f"pushed {repo.name} {git(repo, 'rev-parse', '--short', 'HEAD').stdout.strip()}")


def last_step(tree: Path) -> str:
    try:
        lines = [l for l in (tree / "driver.log").read_text().splitlines() if " STEP " in l]
        return lines[-1].split(" STEP ", 1)[1] if lines else "no step yet"
    except OSError:
        return "no driver.log"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    home = Path.home() / "dev"
    ap.add_argument("--workspace", type=Path, default=home / "experiment-workspace")
    ap.add_argument("--lean-src", type=Path, default=home / "lean_clones/p4/lean_proj/Library/P4")
    ap.add_argument("--lean-repo", type=Path, default=home / "p4-lean")
    ap.add_argument("--remote", default="origin")
    ap.add_argument("--branch", default="main")
    ap.add_argument("--max-mb", type=float, default=50.0)
    a = ap.parse_args(argv)

    if harness_running():
        log("harness run active; skipped")
        return 0
    status = 0
    try:
        sync_with_remote(a.workspace, a.remote, a.branch)
        commit_and_push(a.workspace, ["p4"], f"p4: snapshot after {last_step(a.workspace / 'p4')}",
                        a.remote, a.branch, a.max_mb)
    except Exception as exc:  # noqa: BLE001 - a backup pass must never crash its scheduler
        log(f"workspace: {exc}")
        status = 1
    try:
        dst = a.lean_repo / "Library" / "P4"
        dst.mkdir(parents=True, exist_ok=True)
        for f in sorted(a.lean_src.glob("*.lean")):
            if not (dst / f.name).is_file() or (dst / f.name).read_bytes() != f.read_bytes():
                shutil.copy2(f, dst / f.name)
        git(a.lean_repo, "fetch", "-q", a.remote, a.branch, check=False)
        commit_and_push(a.lean_repo, ["Library/P4"], "Library/P4 snapshot", a.remote, a.branch, a.max_mb)
    except Exception as exc:  # noqa: BLE001
        log(f"p4-lean: {exc}")
        status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
