"""③ Paper session v2.1: parallel sketches → integrated red team → 1-shot REVISE loop.

Changes from v2.0:
- Stage 1 runs `paper.sketchA` and `paper.sketchB` in parallel. If only 2 pools are active
  (e.g. one pool is cooling down), the second sketch gracefully degrades instead of crashing
  so `redteam` still has a distinct pool.
- Stage 1 sketches are optionally checkpointed to disk so a transient `redteam` failure
  does not discard completed sketches.
- Separate `paper.attackA`/`paper.attackB` calls are removed; `redteam` directly critiques
  and judges the sketch(es) with `lean_context` (when available).
- If `redteam` returns `REVISE` (localized/fixable gaps), the targeted sketcher gets 1
  in-session revision round (`paper_revise`) followed by a final `redteam` verdict.
  A second `REVISE` degrades to `GAP` so downstream only sees `PASS` / `GAP` / `FALSE`.
"""

from __future__ import annotations

import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

from harness.core.hashing import sha256_text
from harness.core.schemas import (
    InputLayer,
    PaperVerdict,
    PaperVerdictOutput,
    RoleKind,
    TaskPacket,
)
from harness.pools.router import NoPoolAvailable
from harness.roles.common import (
    AgentCall,
    AgentCallError,
    extract_json_object,
    non_empty_text,
    strip_lean_comments,
)


def _load_checkpoint(path: Path | None, pid: str, node: str, stmt_sha: str) -> dict[str, str] | None:
    if path is None or not path.is_file():
        return None
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None
    if (
        isinstance(data, dict)
        and data.get("pid") == pid
        and data.get("node") == node
        and data.get("lean_stmt_sha") == stmt_sha
        and isinstance(data.get("sketches"), dict)
        and data["sketches"]
    ):
        return {str(k): str(v) for k, v in data["sketches"].items() if isinstance(v, str) and v.strip()}
    return None


def _save_checkpoint(path: Path | None, pid: str, node: str, stmt_sha: str, sketches: dict[str, str]) -> None:
    if path is None:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = {"pid": pid, "node": node, "lean_stmt_sha": stmt_sha, "sketches": sketches}
    path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def _clear_checkpoint(path: Path | None) -> None:
    if path is not None and path.is_file():
        path.unlink(missing_ok=True)


def _run_parallel_sketches(call: AgentCall, dram: dict[str, Any]) -> dict[str, str]:
    def _one(role: RoleKind) -> str:
        return call(role, "paper_sketch", InputLayer.DRAM, dram, non_empty_text)

    sketches: dict[str, str] = {}
    errors: list[Exception] = []
    with ThreadPoolExecutor(max_workers=2) as pool:
        fut_a = pool.submit(_one, RoleKind.PAPER_SKETCH_A)
        fut_b = pool.submit(_one, RoleKind.PAPER_SKETCH_B)
        for label, fut in (("A", fut_a), ("B", fut_b)):
            try:
                sketches[label] = fut.result()
            except (AgentCallError, NoPoolAvailable) as exc:
                errors.append(exc)

    if not sketches:
        # Both sketch calls failed; re-raise the first error
        raise errors[0]
    return sketches


def _build_redteam_input(
    packet: TaskPacket,
    sketches: dict[str, str],
    *,
    revision_round: int = 0,
) -> dict[str, Any]:
    payload: dict[str, Any] = {
        "lean_stmt": strip_lean_comments(packet.lean_stmt),
        "k": packet.k,
        "sketches": [{"id": k, "sketch": sketches[k]} for k in sorted(sketches)],
        "revision_round": revision_round,
    }
    if packet.lean_context:
        payload["lean_context"] = packet.lean_context
    return payload


def run_paper_session(
    call: AgentCall,
    packet: TaskPacket,
    *,
    checkpoint_path: Path | None = None,
) -> PaperVerdictOutput:
    dram = packet.to_dict()
    stmt_sha = sha256_text(packet.lean_stmt)

    sketches = _load_checkpoint(checkpoint_path, packet.pid, packet.node, stmt_sha)
    if not sketches:
        sketches = _run_parallel_sketches(call, dram)
        _save_checkpoint(checkpoint_path, packet.pid, packet.node, stmt_sha, sketches)

    def parse(raw: str) -> PaperVerdictOutput:
        return PaperVerdictOutput.from_dict(extract_json_object(raw), max_k=packet.k)

    verdict = call(
        RoleKind.REDTEAM,
        "paper_redteam",
        InputLayer.DRAM,
        _build_redteam_input(packet, sketches, revision_round=0),
        parse,
    )

    if verdict.verdict == PaperVerdict.REVISE:
        target = verdict.target_sketch if verdict.target_sketch in sketches else min(sketches)
        revise_role = RoleKind.PAPER_SKETCH_A if target == "A" else RoleKind.PAPER_SKETCH_B
        revise_payload = {
            **dram,
            "previous_sketch": sketches[target],
            "redteam_critique": verdict.gaps,
        }
        try:
            revised = call(revise_role, "paper_revise", InputLayer.DRAM, revise_payload, non_empty_text)
        except (AgentCallError, NoPoolAvailable):
            _clear_checkpoint(checkpoint_path)
            return PaperVerdictOutput(
                verdict=PaperVerdict.GAP,
                outline=verdict.outline,
                gaps=verdict.gaps,
                refs=verdict.refs,
                reason=verdict.reason,
            )
        sketches[target] = revised
        _save_checkpoint(checkpoint_path, packet.pid, packet.node, stmt_sha, sketches)
        verdict = call(
            RoleKind.REDTEAM,
            "paper_redteam",
            InputLayer.DRAM,
            _build_redteam_input(packet, sketches, revision_round=1),
            parse,
        )
        if verdict.verdict == PaperVerdict.REVISE:
            verdict = PaperVerdictOutput(
                verdict=PaperVerdict.GAP,
                outline=verdict.outline,
                gaps=verdict.gaps,
                refs=verdict.refs,
                reason=verdict.reason,
            )

    _clear_checkpoint(checkpoint_path)
    return verdict
