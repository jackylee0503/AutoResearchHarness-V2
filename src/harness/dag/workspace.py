"""Lean workspace guard: one writable file per attempt, everything else rolled back (design §5.5).

This *detects* and undoes out-of-scope writes after the agent returns. It does not *prevent*
reads or writes while the agent runs; that needs an OS sandbox around the agent process.
"""

from __future__ import annotations

import fcntl
import os
from collections.abc import Iterator
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path

EXCLUDED_DIRS = frozenset({".lake", ".git"})
RUN_LOCK_REL = ".lake/harness-run.lock"


class LeanProjBusyError(RuntimeError):
    """Another harness run already holds this lean_proj."""


@contextmanager
def lean_proj_run_lock(lean_proj: Path, holder: str) -> Iterator[None]:
    """Hold an exclusive lock on lean_proj for a whole run.

    Two runs on one lean_proj see each other's attempt files as out-of-scope writes and roll
    them back, which corrupts both runs. The lock lives under `.lake`, which snapshots skip.
    """
    path = lean_proj / RUN_LOCK_REL
    path.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(path, os.O_RDWR | os.O_CREAT, 0o644)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            other = path.read_text(encoding="utf-8", errors="replace").strip() or "unknown"
            raise LeanProjBusyError(f"{lean_proj} is in use by another harness run ({other})") from None
        os.ftruncate(fd, 0)
        os.write(fd, f"{holder} pid={os.getpid()}\n".encode())
        yield
    finally:
        os.close(fd)  # closing the descriptor releases the flock


@dataclass(frozen=True)
class Snapshot:
    root: Path
    files: dict[str, bytes]  # posix relative path → content


def attempt_rel_path(node_id: str) -> str:
    return f"Work/{node_id}/Attempt.lean"


def prepare_attempt(lean_proj: Path, node_id: str) -> str:
    rel = attempt_rel_path(node_id)
    path = lean_proj / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists():
        path.write_text("", encoding="utf-8")
    return rel


def snapshot(root: Path) -> Snapshot:
    files: dict[str, bytes] = {}
    for path in sorted(root.rglob("*")):
        rel = path.relative_to(root)
        if rel.parts and rel.parts[0] in EXCLUDED_DIRS:
            continue
        if path.is_file() and not path.is_symlink():
            files[rel.as_posix()] = path.read_bytes()
        elif path.is_symlink():
            files[rel.as_posix()] = b"SYMLINK:" + str(path.readlink()).encode()
    return Snapshot(root=root, files=files)


def changed_paths(before: Snapshot) -> set[str]:
    after = snapshot(before.root).files
    return {
        rel for rel in before.files.keys() | after.keys()
        if before.files.get(rel) != after.get(rel)
    }


def out_of_scope_writes(before: Snapshot, allowed: str) -> list[str]:
    return sorted(p for p in changed_paths(before) if p != allowed)


def rollback(before: Snapshot, paths: list[str]) -> None:
    """Restore each path to its snapshot content, deleting files that did not exist before."""
    for rel in paths:
        target = before.root / rel
        if target.is_symlink() or target.is_file():
            target.unlink()
        if rel in before.files:
            target.parent.mkdir(parents=True, exist_ok=True)
            content = before.files[rel]
            if content.startswith(b"SYMLINK:"):
                target.symlink_to(content[len(b"SYMLINK:"):].decode())
            else:
                target.write_bytes(content)
