"""Per-cycle commit and optional private-repo push for runs/<run_id>/ (§7.1, Phase 5).

Only stages paths under `run_dir` inside the separate `experiment-workspace` git repo.
Refuses to operate outside a git work tree or inside the harness code repo so `harness_sha`
stays clean throughout every run.
"""

from __future__ import annotations

import os
from dataclasses import dataclass
from pathlib import Path

from harness.core.proc import run_process

REPO_ROOT = Path(__file__).resolve().parents[2]
_IDENTITY = ("-c", "user.name=harness", "-c", "user.email=harness@localhost")


class WorkspaceGitError(RuntimeError):
    """Raised when `run_dir` is not in a valid workspace git repository."""


@dataclass(frozen=True)
class CommitInfo:
    sha: str
    pushed: bool
    error: str | None = None


def _clean_git_env() -> dict[str, str]:
    env = dict(os.environ)
    env["GIT_CONFIG_GLOBAL"] = os.devnull
    env["GIT_CONFIG_NOSYSTEM"] = "1"
    return env


def _git(cwd: Path, *args: str, timeout_s: float = 120.0) -> tuple[int | None, str, str]:
    res = run_process(["git", "-C", str(cwd), *args], timeout_s=timeout_s, env=_clean_git_env())
    return res.returncode, res.stdout.strip(), res.stderr.strip()


def discover_git_root(path: Path) -> Path | None:
    """Return the enclosing git work-tree root for `path`, or None if outside git."""
    probe = path.resolve()
    while not probe.exists() and probe.parent != probe:
        probe = probe.parent
    if not probe.is_dir():
        probe = probe.parent
    rc, out, _ = _git(probe, "rev-parse", "--show-toplevel")
    if rc != 0 or not out:
        return None
    return Path(out).resolve()


class RunCommitter:
    """Stages and commits only `run_dir` inside its workspace git repo."""

    def __init__(
        self,
        run_dir: Path,
        *,
        remote: str | None = None,
        branch: str = "main",
        harness_repo: Path = REPO_ROOT,
        timeout_s: float = 120.0,
    ) -> None:
        self.run_dir = run_dir.resolve()
        self.remote = remote
        self.branch = branch
        self.timeout_s = timeout_s

        repo_root = discover_git_root(self.run_dir)
        if repo_root is None:
            raise WorkspaceGitError(f"run_dir is not inside a git work tree: {self.run_dir}")
        if repo_root == harness_repo.resolve():
            raise WorkspaceGitError(
                f"refusing to commit run data into the harness code repo: {repo_root}"
            )
        self.repo_root = repo_root
        try:
            self.rel_run_dir = self.run_dir.relative_to(self.repo_root).as_posix()
        except ValueError as exc:
            raise WorkspaceGitError(f"run_dir {self.run_dir} is outside {self.repo_root}") from exc

    def commit_cycle(self, cycle: int) -> CommitInfo | None:
        """Commit any changes under `run_dir`. Returns None when nothing changed."""
        if not self.run_dir.exists():
            return None

        rc, _, err = _git(self.repo_root, "add", "-A", "--", self.rel_run_dir, timeout_s=self.timeout_s)
        if rc != 0:
            raise WorkspaceGitError(f"git add failed: {err}")

        diff_rc, _, _ = _git(
            self.repo_root, "diff", "--cached", "--quiet", "--", self.rel_run_dir, timeout_s=self.timeout_s
        )
        if diff_rc == 0:
            return None

        msg = f"harness({self.run_dir.name}): cycle {cycle}"
        rc, _, err = _git(
            self.repo_root, *_IDENTITY, "commit", "-q", "-m", msg, "--", self.rel_run_dir,
            timeout_s=self.timeout_s,
        )
        if rc != 0:
            raise WorkspaceGitError(f"git commit failed: {err}")

        _, sha, _ = _git(self.repo_root, "rev-parse", "HEAD", timeout_s=self.timeout_s)
        if not self.remote:
            return CommitInfo(sha=sha, pushed=False, error=None)

        refspec = f"HEAD:{self.branch}" if self.branch else "HEAD"
        push_rc, out, push_err = _git(
            self.repo_root, "push", self.remote, refspec, timeout_s=self.timeout_s
        )
        if push_rc != 0:
            detail = push_err or out or f"exit {push_rc}"
            return CommitInfo(sha=sha, pushed=False, error=detail)
        return CommitInfo(sha=sha, pushed=True, error=None)
