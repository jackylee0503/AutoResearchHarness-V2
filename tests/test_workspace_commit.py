"""Phase 5: per-cycle commit/push of runs/<run_id>/ into the private experiment-workspace repo.

Contract (`harness.workspace_git`):
- `RunCommitter(run_dir, *, remote=None, branch="main", harness_repo=<this repo>)`.
  Raises `WorkspaceGitError` if run_dir is not inside a git work tree, or if that work tree is the
  harness code repo (it must never receive run commits, so `harness_sha` stays clean; §7.1).
- Only paths under run_dir are staged; other workspace files are left alone. Commits use a fixed
  identity (`harness <harness@localhost>`), independent of the user's git config.
- `commit_cycle(cycle) -> CommitInfo | None`: None (and no commit) when run_dir has no changes.
  `CommitInfo(sha, pushed, error)`: with a remote, pushes `HEAD:<branch>`; a failed push is
  reported in `error` and never raises, and the next successful push carries the backlog.
- `Runner(..., committer=c)`: after each cycle's stop check, `c.commit_cycle(cycle)` then a COMMIT
  event `{"sha", "pushed", "error"}`; at run end one last commit, so the run dir is clean and the
  final COMMIT event is itself committed. Without a committer nothing changes (Phase 2 behaviour).
"""

from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path

import pytest
from phase5_support import REPO_ROOT, SCENARIOS, git, init_repo, with_committer

from harness.memory.events import EventStore
from harness.memory.ssd import ssd_state_hash


@pytest.fixture(autouse=True)
def no_user_git_config(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    # The committer must work on a fresh unattended machine with no ~/.gitconfig identity.
    monkeypatch.setenv("GIT_CONFIG_GLOBAL", os.devnull)
    monkeypatch.setenv("GIT_CONFIG_NOSYSTEM", "1")
    monkeypatch.setenv("HOME", str(tmp_path / "home"))


def committer(run_dir: Path, **kw):
    from harness.workspace_git import RunCommitter

    return RunCommitter(run_dir, **kw)


def workspace_run(tmp_path: Path, name: str = "solved", **committer_kw):
    """tmp_path is the workspace repo; make_runner puts the run in runs/r01 and lean_proj beside it."""
    init_repo(tmp_path)
    runner = SCENARIOS[name](tmp_path)
    runner.cfg.run_dir.mkdir(parents=True, exist_ok=True)
    return with_committer(runner, committer(runner.cfg.run_dir, **committer_kw))


# ---------------------------------------------------------------- RunCommitter alone

def test_refuses_run_dir_outside_git(tmp_path: Path) -> None:
    from harness.workspace_git import WorkspaceGitError

    (tmp_path / "runs" / "r01").mkdir(parents=True)
    with pytest.raises(WorkspaceGitError):
        committer(tmp_path / "runs" / "r01")


def test_refuses_the_harness_repo(tmp_path: Path) -> None:
    from harness.workspace_git import WorkspaceGitError

    fake_harness = init_repo(tmp_path / "harness")
    (fake_harness / "runs" / "r01").mkdir(parents=True)
    with pytest.raises(WorkspaceGitError, match="harness"):
        committer(fake_harness / "runs" / "r01", harness_repo=fake_harness)


def test_default_guard_is_this_repo() -> None:
    from harness.workspace_git import WorkspaceGitError

    with pytest.raises(WorkspaceGitError):
        committer(REPO_ROOT / "tests")


def test_commits_only_the_run_dir_with_fixed_identity(tmp_path: Path) -> None:
    ws = init_repo(tmp_path / "ws")
    run_dir = ws / "runs" / "r01"
    (run_dir / "logs").mkdir(parents=True)
    (run_dir / "logs" / "events.jsonl").write_text("{}\n")
    (ws / "notes.txt").write_text("human scratch, not part of the run\n")

    info = committer(run_dir).commit_cycle(1)

    assert info is not None and info.sha == git(ws, "rev-parse", "HEAD")
    assert git(ws, "show", "--name-only", "--format=", "HEAD").splitlines() == ["runs/r01/logs/events.jsonl"]
    assert git(ws, "log", "-1", "--format=%an <%ae>") == "harness <harness@localhost>"
    assert "?? notes.txt" in git(ws, "status", "--porcelain")
    assert "cycle 1" in git(ws, "log", "-1", "--format=%s")


def test_no_changes_means_no_commit(tmp_path: Path) -> None:
    ws = init_repo(tmp_path / "ws")
    run_dir = ws / "runs" / "r01"
    run_dir.mkdir(parents=True)
    (run_dir / "a.txt").write_text("a")
    c = committer(run_dir)
    assert c.commit_cycle(1) is not None
    head = git(ws, "rev-parse", "HEAD")
    assert c.commit_cycle(2) is None
    assert git(ws, "rev-parse", "HEAD") == head


def test_failed_push_is_reported_then_backlog_pushed(tmp_path: Path) -> None:
    ws = init_repo(tmp_path / "ws")
    remote = init_repo(tmp_path / "remote.git", bare=True)
    git(ws, "remote", "add", "origin", str(tmp_path / "missing.git"))
    run_dir = ws / "runs" / "r01"
    run_dir.mkdir(parents=True)
    c = committer(run_dir, remote="origin", branch="exp")

    (run_dir / "a.txt").write_text("1")
    first = c.commit_cycle(1)
    assert first is not None and first.pushed is False and first.error

    git(ws, "remote", "set-url", "origin", str(remote))
    (run_dir / "a.txt").write_text("2")
    second = c.commit_cycle(2)
    assert second is not None and second.pushed is True and second.error is None
    assert git(remote, "rev-parse", "refs/heads/exp") == second.sha
    assert first.sha in git(remote, "log", "--format=%H", "exp").splitlines()


# ---------------------------------------------------------------- Runner integration

def commit_events(run_dir: Path):
    records, _ = EventStore(run_dir).replay()
    return records, [r for r in records if r.event.value == "commit"]


@pytest.mark.parametrize(("name", "cycles"), [("solved", 1), ("retry", 2), ("control", 2)])
def test_one_commit_event_per_cycle(tmp_path: Path, name: str, cycles: int) -> None:
    runner = workspace_run(tmp_path, name)
    runner.run()
    _, commits = commit_events(runner.cfg.run_dir)
    assert [c.cycle for c in commits] == list(range(1, cycles + 1))
    for c in commits:
        assert git(tmp_path, "cat-file", "-t", c.detail["sha"]) == "commit"
        assert c.detail["pushed"] is False and c.detail["error"] is None  # no remote configured


def test_each_commit_holds_the_events_before_its_commit_event(tmp_path: Path) -> None:
    runner = workspace_run(tmp_path, "retry")
    runner.run()
    _, commits = commit_events(runner.cfg.run_dir)
    for c in commits:
        committed = git(tmp_path, "show", f"{c.detail['sha']}:runs/r01/logs/events.jsonl").splitlines()
        assert [json.loads(line)["seq"] for line in committed] == list(range(len(committed)))
        assert len(committed) == c.seq  # everything before this COMMIT event, nothing after


def test_run_dir_is_clean_after_run_and_lean_proj_untouched(tmp_path: Path) -> None:
    runner = workspace_run(tmp_path, "control")
    runner.run()
    assert git(tmp_path, "status", "--porcelain", "--", "runs/r01") == ""
    tracked = git(tmp_path, "ls-files").splitlines()
    assert tracked and all(p.startswith("runs/r01/") for p in tracked)  # lean_proj never committed


def test_committed_events_replay_from_clean_checkout(tmp_path: Path) -> None:
    remote = init_repo(tmp_path / "remote.git", bare=True)
    ws = tmp_path / "ws"
    init_repo(ws)
    git(ws, "remote", "add", "origin", str(remote))
    runner = SCENARIOS["split"](ws)
    runner.cfg.run_dir.mkdir(parents=True, exist_ok=True)
    runner = with_committer(runner, committer(runner.cfg.run_dir, remote="origin", branch="exp"))
    runner.run()

    _, commits = commit_events(runner.cfg.run_dir)
    assert all(c.detail["pushed"] for c in commits)
    clone = tmp_path / "clone"
    subprocess.run(["git", "clone", "-q", "-b", "exp", str(remote), str(clone)], check=True)
    _, state = EventStore(clone / "runs" / "r01").replay(verify_disk_ssd=True)
    _, live = EventStore(runner.cfg.run_dir).replay(verify_disk_ssd=True)
    assert ssd_state_hash(state) == ssd_state_hash(live)


def test_without_committer_no_commit_events(tmp_path: Path) -> None:
    runner = SCENARIOS["solved"](tmp_path)
    runner.run()
    _, commits = commit_events(runner.cfg.run_dir)
    assert commits == []
