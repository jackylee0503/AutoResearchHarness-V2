"""Append-only hash-chained event store and deterministic replay (§5.6 Principle 3, §7.2)."""

from __future__ import annotations

from datetime import datetime, timezone
import json
from pathlib import Path
from typing import Any

from harness.core.hashing import GENESIS_HASH, compute_event_hash
from harness.core.schemas import EventKind, EventRecord
from harness.memory.ssd import (
    SSDState,
    apply_event,
    ssd_state_hash,
    verify_ssd_on_disk,
    write_ssd_projection,
)


class HashChainError(ValueError):
    """Raised when events.jsonl fails sequence, hash-chain, or SSD projection verification."""


def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).isoformat()


class EventStore:
    """Single source of truth for run state: append-only logs/events.jsonl."""

    def __init__(self, run_dir: Path) -> None:
        self.run_dir = run_dir
        self.events_path = run_dir / "logs" / "events.jsonl"

    def append(
        self,
        *,
        cycle: int,
        pid: str,
        node: str | None,
        event: EventKind,
        detail: dict[str, Any],
        ts: str | None = None,
        sync_ssd: bool = True,
    ) -> tuple[EventRecord, SSDState]:
        """Validate, hash-chain, append one event, and optionally materialize SSD projection."""
        records, current_state = self.replay(verify_disk_ssd=False)
        next_seq = len(records)
        prev_hash = records[-1].event_hash if records else GENESIS_HASH
        timestamp = ts or _utc_now_iso()

        provisional = EventRecord(
            seq=next_seq,
            ts=timestamp,
            cycle=cycle,
            pid=pid,
            node=node,
            event=event,
            detail=dict(detail),
            prev_hash=prev_hash,
            ssd_hash="PENDING",
            event_hash="PENDING",
        )
        new_state = apply_event(current_state, provisional)
        new_ssd_hash = ssd_state_hash(new_state)

        payload = {
            "seq": next_seq,
            "ts": timestamp,
            "cycle": cycle,
            "pid": pid,
            "node": node,
            "event": event.value,
            "detail": dict(detail),
            "prev_hash": prev_hash,
            "ssd_hash": new_ssd_hash,
        }
        event_hash = compute_event_hash(payload)
        final_record = EventRecord(
            seq=next_seq,
            ts=timestamp,
            cycle=cycle,
            pid=pid,
            node=node,
            event=event,
            detail=dict(detail),
            prev_hash=prev_hash,
            ssd_hash=new_ssd_hash,
            event_hash=event_hash,
        )

        self.events_path.parent.mkdir(parents=True, exist_ok=True)
        with self.events_path.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(final_record.to_dict(), sort_keys=True, ensure_ascii=False) + "\n")
            fh.flush()

        if sync_ssd:
            write_ssd_projection(self.run_dir, new_state)

        return final_record, new_state

    def replay(
        self,
        *,
        up_to_cycle: int | None = None,
        verify_disk_ssd: bool = False,
    ) -> tuple[list[EventRecord], SSDState]:
        """Verify the hash chain from seq 0 and reconstruct SSDState.

        If up_to_cycle is provided, stops replaying once event.cycle > up_to_cycle
        (while still verifying the hash chain for all replayed events).
        """
        state = SSDState()
        records: list[EventRecord] = []

        if not self.events_path.is_file():
            if verify_disk_ssd and up_to_cycle is None:
                verify_ssd_on_disk(self.run_dir, state)
            return records, state

        expected_prev_hash = GENESIS_HASH
        raw_lines = self.events_path.read_text(encoding="utf-8").splitlines()

        for line_no, raw_line in enumerate(raw_lines, start=1):
            if not raw_line.strip():
                continue
            try:
                parsed = json.loads(raw_line)
            except json.JSONDecodeError as exc:
                raise HashChainError(f"line {line_no}: invalid JSON: {exc}") from exc

            rec = EventRecord.from_dict(parsed)

            if up_to_cycle is not None and rec.cycle > up_to_cycle:
                break

            expected_seq = len(records)
            if rec.seq != expected_seq:
                raise HashChainError(
                    f"line {line_no}: expected seq {expected_seq}, got {rec.seq}"
                )

            if rec.prev_hash != expected_prev_hash:
                raise HashChainError(
                    f"line {line_no} (seq={rec.seq}): prev_hash mismatch "
                    f"(expected {expected_prev_hash}, got {rec.prev_hash})"
                )

            recomputed_event_hash = compute_event_hash(rec.to_dict())
            if rec.event_hash != recomputed_event_hash:
                raise HashChainError(
                    f"line {line_no} (seq={rec.seq}): event_hash mismatch "
                    f"(expected {recomputed_event_hash}, got {rec.event_hash})"
                )

            state = apply_event(state, rec)
            recomputed_ssd_hash = ssd_state_hash(state)
            if rec.ssd_hash != recomputed_ssd_hash:
                raise HashChainError(
                    f"line {line_no} (seq={rec.seq}): ssd_hash mismatch "
                    f"(expected {recomputed_ssd_hash}, got {rec.ssd_hash})"
                )

            records.append(rec)
            expected_prev_hash = rec.event_hash

        if verify_disk_ssd and up_to_cycle is None:
            verify_ssd_on_disk(self.run_dir, state)

        return records, state
