"""DRAM, Cache (with lean_stmt_sha invalidation), and Register layers (§5.3–§5.5)."""

from __future__ import annotations

import json
from pathlib import Path

from harness.core.schemas import (
    BlueprintNode,
    CacheEntry,
    PaperVerdict,
    RegisterPacket,
    SchemaViolationError,
    TaskPacket,
)


class DRAMStore:
    """Single-cycle task packet store (dram/current_task.json, §5.3)."""

    def __init__(self, run_dir: Path) -> None:
        self.path = run_dir / "dram" / "current_task.json"

    def write(self, packet: TaskPacket) -> None:
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.path.write_text(
            json.dumps(packet.to_dict(), indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )

    def read(self) -> TaskPacket | None:
        if not self.path.is_file():
            return None
        return TaskPacket.from_dict(json.loads(self.path.read_text(encoding="utf-8")))

    def clear(self) -> None:
        if self.path.is_file():
            self.path.unlink()


class CacheStore:
    """Per-node Paper session verdict cache (cache/<pid>/<node>.json, §5.4)."""

    def __init__(self, run_dir: Path) -> None:
        self.cache_dir = run_dir / "cache"

    def _entry_path(self, pid: str, node_id: str) -> Path:
        return self.cache_dir / pid / f"{node_id}.json"

    def put(self, pid: str, entry: CacheEntry) -> None:
        path = self._entry_path(pid, entry.node)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(
            json.dumps(entry.to_dict(), indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )

    def get(self, pid: str, node_id: str, *, expected_lean_stmt_sha: str) -> CacheEntry | None:
        """Return CacheEntry only if lean_stmt_sha matches; invalidate stale entries."""
        path = self._entry_path(pid, node_id)
        if not path.is_file():
            return None
        entry = CacheEntry.from_dict(json.loads(path.read_text(encoding="utf-8")))
        if entry.lean_stmt_sha != expected_lean_stmt_sha:
            path.unlink(missing_ok=True)
            return None
        return entry

    def invalidate(self, pid: str, node_id: str) -> bool:
        """Delete cached verdict (e.g., on node re-split or statement change)."""
        path = self._entry_path(pid, node_id)
        if path.is_file():
            path.unlink()
            return True
        return False

    def load_all_valid(self, pid: str, nodes: dict[str, BlueprintNode]) -> dict[str, CacheEntry]:
        """Load all non-stale cache entries for a problem's current nodes."""
        valid: dict[str, CacheEntry] = {}
        for nid, node in nodes.items():
            entry = self.get(pid, nid, expected_lean_stmt_sha=node.lean_stmt_sha)
            if entry is not None:
                valid[nid] = entry
        return valid


def build_register_packet(
    *,
    node: BlueprintNode,
    cache: CacheEntry,
    last_errors: list[str],
    write_path: str,
) -> RegisterPacket:
    """Build strictly Lean-only RegisterPacket for the Lean agent (§1-3, §5.5).

    Excludes informal descriptions, literature briefs, and discussion text.
    Caps last_errors to the 3 most recent gate error strings.
    """
    if cache.node != node.id:
        raise SchemaViolationError(
            f"cache.node {cache.node!r} != node.id {node.id!r}", "cache.node"
        )
    if cache.lean_stmt_sha != node.lean_stmt_sha:
        raise SchemaViolationError(
            "stale cache: lean_stmt_sha does not match node", "cache.lean_stmt_sha"
        )
    if cache.verdict != PaperVerdict.PASS:
        raise SchemaViolationError(
            f"cannot build RegisterPacket for non-PASS cache verdict {cache.verdict.value!r}",
            "cache.verdict",
        )
    return RegisterPacket(
        node=node.id,
        lean_stmt=node.lean_stmt,
        outline=list(cache.outline),
        refs=list(cache.refs),
        last_errors=list(last_errors[-3:]),
        write_path=write_path,
    )
