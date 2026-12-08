"""Tests for append-only event store, hash chain tamper detection, and SSD replay (§5.6)."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from harness.core.hashing import compute_event_hash, sha256_text
from harness.core.schemas import (
    BlueprintNode,
    EventKind,
    NodeStatus,
    ProblemOutcome,
    RootKind,
    SchemaViolationError,
)
from harness.memory.events import EventStore, HashChainError
from harness.memory.ssd import SSDTamperError, ssd_state_hash


def _make_node(
    node_id: str,
    stmt: str,
    *,
    parent: str | None = None,
    depth: int = 0,
    created_cycle: int = 0,
    root_kind: RootKind | None = None,
) -> dict:
    return BlueprintNode(
        id=node_id,
        parent=parent,
        children=[],
        status=NodeStatus.OPEN,
        informal=f"informal for {node_id}",
        lean_stmt=stmt,
        lean_stmt_sha=sha256_text(stmt),
        split_check="PASS" if parent is not None else None,
        depth=depth,
        visits=0,
        attempts=0,
        created_cycle=created_cycle,
        root_kind=root_kind,
    ).to_dict()


def test_full_lifecycle_replay_and_upward_propagation(tmp_path: Path) -> None:
    store = EventStore(tmp_path)

    store.append(
        cycle=0,
        pid="P1",
        node="P1.root",
        event=EventKind.PROBLEM_INIT,
        detail={
            "target_root": _make_node(
                "P1.root", "theorem target : A -> C := sorry", root_kind=RootKind.TARGET
            ),
            "negation_root": _make_node(
                "P1.neg", "theorem neg_target : Not (A -> C) := sorry", root_kind=RootKind.NEGATION
            ),
        },
    )

    store.append(
        cycle=1,
        pid="P1",
        node="P1.root",
        event=EventKind.PAPER_VERDICT,
        detail={"verdict": "GAP", "gaps": ["need intermediate B"]},
    )

    store.append(
        cycle=2,
        pid="P1",
        node="P1.root",
        event=EventKind.SPLIT_CHECK,
        detail={
            "result": "PASS",
            "skeleton": "fun h => l2 (l1 h)",
            "children": [
                _make_node("P1.n1", "lemma l1 : A -> B := sorry", parent="P1.root", depth=1, created_cycle=2),
                _make_node("P1.n2", "lemma l2 : B -> C := sorry", parent="P1.root", depth=1, created_cycle=2),
            ],
        },
    )

    store.append(cycle=3, pid="P1", node="P1.n1", event=EventKind.PAPER_VERDICT, detail={"verdict": "PASS"})
    store.append(cycle=3, pid="P1", node="P1.n1", event=EventKind.GATE, detail={"result": "FAIL"})
    store.append(cycle=4, pid="P1", node="P1.n1", event=EventKind.GATE, detail={"result": "PASS"})

    _, mid_state = store.replay(verify_disk_ssd=True)
    assert mid_state.blueprints["P1"].nodes["P1.n1"].status == NodeStatus.PROVED
    assert mid_state.blueprints["P1"].nodes["P1.n1"].attempts == 2
    assert mid_state.blueprints["P1"].nodes["P1.root"].status == NodeStatus.SPLIT
    assert mid_state.blueprints["P1"].outcome == ProblemOutcome.IN_PROGRESS

    store.append(cycle=5, pid="P1", node="P1.n2", event=EventKind.PAPER_VERDICT, detail={"verdict": "PASS"})
    _, final_state = store.append(cycle=5, pid="P1", node="P1.n2", event=EventKind.GATE, detail={"result": "PASS"})

    assert final_state.blueprints["P1"].nodes["P1.n2"].status == NodeStatus.PROVED
    # Children proved does not prove the parent: the assembled parent must pass the gate (§3.1).
    assert final_state.blueprints["P1"].nodes["P1.root"].status == NodeStatus.SPLIT
    assert final_state.blueprints["P1"].outcome == ProblemOutcome.IN_PROGRESS

    _, final_state = store.append(cycle=5, pid="P1", node="P1.root", event=EventKind.GATE,
                                  detail={"result": "PASS", "source": "assembly"})
    assert final_state.blueprints["P1"].nodes["P1.root"].status == NodeStatus.PROVED
    assert final_state.blueprints["P1"].outcome == ProblemOutcome.SOLVED

    # Historical replay at cycle 2 must match the pre-proof state
    recs_c2, state_c2 = store.replay(up_to_cycle=2)
    assert len(recs_c2) == 3
    assert state_c2.blueprints["P1"].nodes["P1.n1"].status == NodeStatus.OPEN
    assert state_c2.blueprints["P1"].outcome == ProblemOutcome.IN_PROGRESS

    # Full replay with disk verification must match final_state hash exactly
    recs_all, replayed = store.replay(verify_disk_ssd=True)
    assert len(recs_all) == 9
    assert ssd_state_hash(replayed) == ssd_state_hash(final_state)


def test_negation_root_proved_sets_disproved(tmp_path: Path) -> None:
    store = EventStore(tmp_path)
    store.append(
        cycle=0,
        pid="P2",
        node="P2.root",
        event=EventKind.PROBLEM_INIT,
        detail={
            "target_root": _make_node("P2.root", "theorem t : P := sorry", root_kind=RootKind.TARGET),
            "negation_root": _make_node("P2.neg", "theorem nt : Not P := sorry", root_kind=RootKind.NEGATION),
        },
    )
    store.append(cycle=1, pid="P2", node="P2.neg", event=EventKind.PAPER_VERDICT, detail={"verdict": "PASS"})
    _, state = store.append(cycle=1, pid="P2", node="P2.neg", event=EventKind.GATE, detail={"result": "PASS"})
    assert state.blueprints["P2"].outcome == ProblemOutcome.DISPROVED


def test_false_child_kills_split_and_reopens_parent(tmp_path: Path) -> None:
    store = EventStore(tmp_path)
    store.append(
        cycle=0,
        pid="P1",
        node="P1.root",
        event=EventKind.PROBLEM_INIT,
        detail={"target_root": _make_node("P1.root", "theorem t : A -> C := sorry", root_kind=RootKind.TARGET)},
    )
    store.append(
        cycle=1,
        pid="P1",
        node="P1.root",
        event=EventKind.SPLIT_CHECK,
        detail={
            "result": "PASS",
            "skeleton": "fun h => l2 (l1 h)",
            "children": [
                _make_node("P1.n1", "lemma l1 : A -> B := sorry", parent="P1.root", depth=1, created_cycle=1),
                _make_node("P1.n2", "lemma l2 : B -> C := sorry", parent="P1.root", depth=1, created_cycle=1),
            ],
        },
    )
    _, state = store.append(
        cycle=2,
        pid="P1",
        node="P1.n1",
        event=EventKind.PAPER_VERDICT,
        detail={"verdict": "FALSE", "reason": "counterexample for B"},
    )
    bp = state.blueprints["P1"]
    assert bp.nodes["P1.n1"].status == NodeStatus.DEAD
    assert bp.nodes["P1.n2"].status == NodeStatus.DEAD
    assert bp.nodes["P1.root"].status == NodeStatus.OPEN
    assert bp.nodes["P1.root"].children == []
    assert bp.outcome == ProblemOutcome.IN_PROGRESS


def test_empty_split_forbidden_in_projection(tmp_path: Path) -> None:
    store = EventStore(tmp_path)
    same_stmt = "theorem t : A -> C := sorry"
    store.append(
        cycle=0,
        pid="P1",
        node="P1.root",
        event=EventKind.PROBLEM_INIT,
        detail={"target_root": _make_node("P1.root", same_stmt, root_kind=RootKind.TARGET)},
    )
    with pytest.raises(SchemaViolationError, match="empty split forbidden"):
        store.append(
            cycle=1,
            pid="P1",
            node="P1.root",
            event=EventKind.SPLIT_CHECK,
            detail={
                "result": "PASS",
                "skeleton": "fun h => l2 (l1 h)",
                "children": [
                    _make_node("P1.n1", same_stmt, parent="P1.root", depth=1, created_cycle=1),
                ],
            },
        )


def test_detects_single_byte_tampering_in_events_jsonl(tmp_path: Path) -> None:
    store = EventStore(tmp_path)
    store.append(
        cycle=0,
        pid="P1",
        node="P1.root",
        event=EventKind.PROBLEM_INIT,
        detail={"target_root": _make_node("P1.root", "theorem t : True := sorry", root_kind=RootKind.TARGET)},
    )
    store.append(cycle=1, pid="P1", node="P1.root", event=EventKind.PAPER_VERDICT, detail={"verdict": "PASS"})

    lines = store.events_path.read_text(encoding="utf-8").splitlines()
    tampered = json.loads(lines[1])
    tampered["detail"]["verdict"] = "GAP"
    lines[1] = json.dumps(tampered, sort_keys=True)
    store.events_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

    with pytest.raises(HashChainError, match="event_hash mismatch"):
        store.replay()


def test_detects_resigned_middle_event_breaking_prev_hash(tmp_path: Path) -> None:
    store = EventStore(tmp_path)
    store.append(
        cycle=0,
        pid="P1",
        node="P1.root",
        event=EventKind.PROBLEM_INIT,
        detail={"target_root": _make_node("P1.root", "theorem t : True := sorry", root_kind=RootKind.TARGET)},
    )
    store.append(cycle=1, pid="P1", node="P1.root", event=EventKind.PAPER_VERDICT, detail={"verdict": "GAP"})
    store.append(cycle=2, pid="P1", node="P1.root", event=EventKind.PAPER_VERDICT, detail={"verdict": "PASS"})

    lines = store.events_path.read_text(encoding="utf-8").splitlines()
    rec1 = json.loads(lines[1])
    rec1["ts"] = "2099-01-01T00:00:00+00:00"
    rec1["event_hash"] = compute_event_hash(rec1)
    lines[1] = json.dumps(rec1, sort_keys=True)
    store.events_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

    with pytest.raises(HashChainError, match="prev_hash mismatch"):
        store.replay()


def test_detects_manual_disk_tampering_of_ssd_projection(tmp_path: Path) -> None:
    store = EventStore(tmp_path)
    store.append(
        cycle=0,
        pid="P1",
        node="P1.root",
        event=EventKind.PROBLEM_INIT,
        detail={"target_root": _make_node("P1.root", "theorem t : True := sorry", root_kind=RootKind.TARGET)},
    )

    bp_path = tmp_path / "ssd" / "blueprint" / "P1.json"
    bp_data = json.loads(bp_path.read_text(encoding="utf-8"))
    bp_data["outcome"] = "SOLVED"
    bp_path.write_text(json.dumps(bp_data, indent=2), encoding="utf-8")

    with pytest.raises(SSDTamperError, match="on-disk SSD projection tampered"):
        store.replay(verify_disk_ssd=True)


def test_append_notices_writes_from_another_store(tmp_path: Path) -> None:
    """The append fast path must not reuse a stale tail after someone else appended."""
    a, b = EventStore(tmp_path), EventStore(tmp_path)
    stmt = "theorem t : True := sorry"
    root = {"id": "P1.root", "parent": None, "children": [], "status": "OPEN", "informal": "",
            "lean_stmt": stmt, "lean_stmt_sha": sha256_text(stmt), "split_check": None, "depth": 0,
            "visits": 0, "attempts": 0, "created_cycle": 0, "root_kind": "TARGET"}
    a.append(cycle=0, pid="P1", node=None, event=EventKind.PROBLEM_INIT,
             detail={"target_root": root, "negation_root": None})
    b.append(cycle=1, pid="P1", node="P1.root", event=EventKind.PAPER_VERDICT, detail={"verdict": "GAP"})
    rec, _ = a.append(cycle=2, pid="P1", node="P1.root", event=EventKind.PAPER_VERDICT,
                      detail={"verdict": "GAP"})
    assert rec.seq == 2
    records, state = a.replay(verify_disk_ssd=True)
    assert len(records) == 3 and state.blueprints["P1"].nodes["P1.root"].visits == 2
