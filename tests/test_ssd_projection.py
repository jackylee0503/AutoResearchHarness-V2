"""Tests for SSD projection, Scheduler view expiry, DRAM/Cache/Register, and HDD archive (§5)."""

from __future__ import annotations

from pathlib import Path

import pytest

from harness.core.hashing import sha256_text
from harness.core.schemas import (
    BlueprintNode,
    CacheEntry,
    CallExit,
    CallLog,
    EventKind,
    FailureKind,
    FailureRecord,
    InputLayer,
    InstructionRef,
    NodeStatus,
    OutputRef,
    PaperVerdict,
    RoleKind,
    RootKind,
    SchedulerAction,
    SchemaViolationError,
    TaskPacket,
    TokenUsage,
)
from harness.memory.archive import ArchiveStore, load_prompt_template
from harness.memory.events import EventStore
from harness.memory.layers import CacheStore, DRAMStore, build_register_packet
from harness.memory.ssd import build_scheduler_view


def _root_dict(node_id: str, stmt: str) -> dict:
    return BlueprintNode(
        id=node_id,
        parent=None,
        children=[],
        status=NodeStatus.OPEN,
        informal="Original locked informal problem text",
        lean_stmt=stmt,
        lean_stmt_sha=sha256_text(stmt),
        split_check=None,
        depth=0,
        visits=0,
        attempts=0,
        created_cycle=0,
        root_kind=RootKind.TARGET,
    ).to_dict()


def test_scheduler_view_filters_expired_failures_without_mutating_ssd(tmp_path: Path) -> None:
    store = EventStore(tmp_path)
    stmt = "theorem target : 1 + 1 = 2 := sorry"
    store.append(
        cycle=0,
        pid="P1",
        node="P1.root",
        event=EventKind.PROBLEM_INIT,
        detail={"target_root": _root_dict("P1.root", stmt)},
    )

    f1 = FailureRecord(
        pid="P1",
        node="P1.root",
        kind=FailureKind.FALSE,
        claim="route A",
        reason="counterexample x=0",
        evidence="archive/paper/P1.root/s1/attack.txt",
        cycle=5,
        expires_after_cycles=10,
    )
    f2 = FailureRecord(
        pid="P1",
        node="P1.root",
        kind=FailureKind.GAP_LOOP,
        claim="route B",
        reason="3 consecutive GAPs",
        evidence="archive/paper/P1.root/s2/verdict.json",
        cycle=12,
        expires_after_cycles=20,
    )
    store.append(cycle=5, pid="P1", node="P1.root", event=EventKind.FAILURE_RECORDED, detail={"failure": f1.to_dict()})
    _, state = store.append(
        cycle=12, pid="P1", node="P1.root", event=EventKind.FAILURE_RECORDED, detail={"failure": f2.to_dict()}
    )

    # At cycle 14: both f1 (expires at 15) and f2 (expires at 32) are active
    view_c14 = build_scheduler_view(state, current_cycle=14)
    assert len(view_c14["problems"][0]["active_failures"]) == 2

    # At cycle 15: f1 is expired and excluded from view, but remains intact on SSD
    view_c15 = build_scheduler_view(state, current_cycle=15)
    active_c15 = view_c15["problems"][0]["active_failures"]
    assert len(active_c15) == 1
    assert active_c15[0]["claim"] == "route B"
    assert len(state.failures["P1"]) == 2


def test_cache_invalidation_on_lean_stmt_sha_change(tmp_path: Path) -> None:
    cache = CacheStore(tmp_path)
    sha_v1 = sha256_text("lemma l1 : P := sorry")
    sha_v2 = sha256_text(r"lemma l1 : P /\ Q := sorry")

    entry = CacheEntry(
        node="P1.n1",
        lean_stmt_sha=sha_v1,
        verdict=PaperVerdict.GAP,
        outline=["step 1"],
        gaps=["missing Q"],
        refs=["Mathlib.Init"],
        session="s01",
    )
    cache.put("P1", entry)
    assert cache.get("P1", "P1.n1", expected_lean_stmt_sha=sha_v1) == entry

    # Mismatched sha must return None and delete stale file
    assert cache.get("P1", "P1.n1", expected_lean_stmt_sha=sha_v2) is None
    assert not (tmp_path / "cache" / "P1" / "P1.n1.json").exists()


def test_dram_roundtrip_and_register_caps_errors_and_strips_informal(tmp_path: Path) -> None:
    dram = DRAMStore(tmp_path)
    packet = TaskPacket(
        cycle=3,
        pid="P1",
        node="P1.n1",
        action=SchedulerAction.PAPER,
        informal="secret problem context",
        lean_stmt="lemma l1 : True := sorry",
        parent_informal="parent context",
        failures=[],
        k=5,
    )
    dram.write(packet)
    assert dram.read() == packet
    dram.clear()
    assert dram.read() is None

    stmt = "lemma l1 : True := sorry"
    node = BlueprintNode(
        id="P1.n1",
        parent="P1.root",
        children=[],
        status=NodeStatus.LEAF_READY,
        informal="MUST NOT LEAK TO LEAN AGENT",
        lean_stmt=stmt,
        lean_stmt_sha=sha256_text(stmt),
        split_check="PASS",
        depth=1,
        visits=1,
        attempts=0,
        created_cycle=2,
    )
    pass_cache = CacheEntry(
        node="P1.n1",
        lean_stmt_sha=node.lean_stmt_sha,
        verdict=PaperVerdict.PASS,
        outline=["use trivial"],
        gaps=[],
        refs=["Init.Core"],
        session="s02",
    )
    reg = build_register_packet(
        node=node,
        cache=pass_cache,
        last_errors=["err1", "err2", "err3", "err4"],
        write_path="Work/P1.n1/Attempt.lean",
    )
    assert reg.last_errors == ["err2", "err3", "err4"]
    assert "informal" not in reg.to_dict()

    # Non-PASS cache cannot build a RegisterPacket
    gap_cache = CacheEntry(
        node="P1.n1",
        lean_stmt_sha=node.lean_stmt_sha,
        verdict=PaperVerdict.GAP,
        outline=[],
        gaps=["gap1"],
        refs=[],
        session="s03",
    )
    with pytest.raises(SchemaViolationError, match="non-PASS"):
        build_register_packet(
            node=node, cache=gap_cache, last_errors=[], write_path="Work/P1.n1/Attempt.lean"
        )


def test_archive_append_only_and_prompt_template_sha(tmp_path: Path) -> None:
    archive = ArchiveStore(tmp_path)
    p_rel, p_sha = archive.write_call_prompt("c000001", "hello prompt")
    o_rel, o_sha = archive.write_call_output("c000001", '{"ok":true}')
    assert p_rel == "archive/calls/c000001.prompt.txt"
    assert o_rel == "archive/calls/c000001.output.txt"

    # Append-only HDD refuses overwriting an existing artifact
    with pytest.raises(FileExistsError):
        archive.write_call_prompt("c000001", "overwrite attempt")

    prompts_dir = Path(__file__).resolve().parents[1] / "prompts"
    text, tpl_sha = load_prompt_template(prompts_dir, "scheduler")
    assert "Scheduler" in text
    assert len(tpl_sha) == 64

    call = CallLog(
        call_id="c000001",
        run_id="r01",
        harness_sha="abc123",
        cycle=1,
        pid="P1",
        node="P1.root",
        role=RoleKind.SCHEDULER,
        pool="codex",
        model="gpt-6.2-sol",
        model_params={"reasoning": "high"},
        started_at="2026-12-08T10:00:00Z",
        ended_at="2026-12-08T10:00:05Z",
        duration_s=5.0,
        tokens=TokenUsage(input=None, cached_input=None, output=None, reasoning=None, source=None),
        instruction=InstructionRef(
            template_id="scheduler",
            template_sha=tpl_sha,
            prompt_sha=p_sha,
            prompt_path=p_rel,
        ),
        input_layer=InputLayer.SSD_VIEW,
        input_sha="deadbeef",
        output=OutputRef(path=o_rel, sha=o_sha, schema_valid=True),
        exit=CallExit.OK,
    )
    archive.append_call_log(call)
    assert archive.read_call_logs() == [call]
