"""Unattended execution helpers (Phase 5 / §5 Phase 0)."""

from __future__ import annotations

import sys


def keep_awake_argv(argv: list[str], *, platform: str = sys.platform) -> list[str]:
    """Wrap `argv` with `caffeinate -i` on macOS (darwin) so idle sleep cannot interrupt a run."""
    if platform == "darwin":
        return ["caffeinate", "-i", *argv]
    return list(argv)
