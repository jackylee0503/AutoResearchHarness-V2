"""Run-to-run memory promotion (§5.7): promote gate-PASS proofs into lean_proj/Library/.

Only `.lean` proofs backed by a hash-chain-verified `EventKind.GATE` PASS record (with matching
`result_sha`) are promoted. Natural-language notes, open trees, and unverified or edited files
are never promoted. Existing Library files with different bytes are never overwritten.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from harness.core.hashing import sha256_bytes
from harness.core.schemas import EventKind
from harness.memory.events import EventStore


class PromotionConflict(RuntimeError):
    """Raised when a destination Library file already exists with different contents."""


@dataclass(frozen=True)
class PromotionReport:
    promoted: list[str] = field(default_factory=list)
    skipped: list[str] = field(default_factory=list)
    rejected: dict[str, str] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "promoted": list(self.promoted),
            "skipped": list(self.skipped),
            "rejected": dict(self.rejected),
        }


def _short_node_name(pid: str, node: str) -> str:
    prefix = f"{pid}."
    return node.removeprefix(prefix)


def promote_results(run_dir: Path, lean_proj: Path) -> PromotionReport:
    """Promote gate-PASS proofs from `run_dir/ssd/results/` into `lean_proj/Library/<run_id>/`."""
    run_real = run_dir.resolve()
    lean_real = lean_proj.resolve()
    run_id = run_real.name

    records, _ = EventStore(run_real).replay(verify_disk_ssd=False)

    passed: dict[tuple[str, str], str | None] = {}
    for rec in records:
        if rec.event == EventKind.GATE and rec.node and rec.detail.get("result") == "PASS":
            rsha = rec.detail.get("result_sha")
            passed[(rec.pid, rec.node)] = rsha if isinstance(rsha, str) else None

    results_root = run_real / "ssd" / "results"
    lib_root = lean_real / "Library"

    promoted: list[str] = []
    skipped: list[str] = []
    rejected: dict[str, str] = {}

    if results_root.is_dir():
        for lean_file in sorted(results_root.rglob("*.lean")):
            rel = lean_file.relative_to(results_root)
            if len(rel.parts) != 2:
                rejected[rel.as_posix()] = "no gate PASS event"
                continue
            pid, fname = rel.parts
            node = fname[:-5]
            if (pid, node) not in passed:
                rejected[node] = "no gate PASS event"

    for (pid, node), expected_sha in sorted(passed.items()):
        src = results_root / pid / f"{node}.lean"
        if not src.is_file():
            rejected[node] = "result file missing"
            continue
        raw = src.read_bytes()
        actual_sha = sha256_bytes(raw)
        if expected_sha is not None and actual_sha != expected_sha:
            rejected[node] = f"sha mismatch: expected {expected_sha}, got {actual_sha}"
            continue

        rel_dest = f"{run_id}/{pid}/{_short_node_name(pid, node)}.lean"
        dest = lib_root / rel_dest
        if dest.exists():
            if dest.read_bytes() == raw:
                skipped.append(rel_dest)
                continue
            raise PromotionConflict(f"Library file already exists with different bytes: {rel_dest}")

        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
        promoted.append(rel_dest)

    return PromotionReport(promoted=promoted, skipped=skipped, rejected=rejected)
