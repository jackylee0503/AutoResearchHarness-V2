"""Phase 5 dry-run acceptance checker (plan §10-3).

Verifies:
- event hash chain, on-disk SSD projection, and gate-PASS result file SHAs
- `final_state.json` matches replayed `ssd_hash`, `events`, and `last_event_hash`
- problem outcomes match `expected` exactly (no missing or extra pids)
- `logs/violations.jsonl` has at most `allowed_violations` records
- every `logs/calls.jsonl` record has its prompt and output archived with matching SHA-256
  and no call has exit `"violation"` (beyond allowed violations)
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from harness.core.hashing import sha256_file
from harness.core.schemas import CallExit, EventKind, EventRecord
from harness.memory.archive import ArchiveStore
from harness.memory.events import EventStore, HashChainError
from harness.memory.ssd import SSDTamperError, ssd_state_hash


def verify_result_shas(run_dir: Path, records: list[EventRecord]) -> list[str]:
    """Verify every `ssd/results/<pid>/<node>.lean` backed by a GATE PASS `result_sha`."""
    errors: list[str] = []
    latest_pass: dict[tuple[str, str], str] = {}
    for rec in records:
        if rec.event == EventKind.GATE and rec.node and rec.detail.get("result") == "PASS":
            rsha = rec.detail.get("result_sha")
            if isinstance(rsha, str) and rsha:
                latest_pass[(rec.pid, rec.node)] = rsha

    for (pid, node), expected_sha in sorted(latest_pass.items()):
        path = run_dir / "ssd" / "results" / pid / f"{node}.lean"
        if not path.is_file():
            errors.append(f"missing gate-PASS result file: ssd/results/{pid}/{node}.lean")
            continue
        actual = sha256_file(path)
        if actual != expected_sha:
            errors.append(
                f"result file sha mismatch for {node}: expected {expected_sha}, got {actual}"
            )
    return errors


def check_acceptance(
    run_dir: Path,
    expected: dict[str, str],
    *,
    allowed_violations: int = 0,
) -> list[str]:
    """Return a list of human-readable failures, or [] when the dry run passes all criteria."""
    run_real = run_dir.resolve()
    failures: list[str] = []

    try:
        records, state = EventStore(run_real).replay(verify_disk_ssd=True)
    except (HashChainError, SSDTamperError, ValueError, OSError) as exc:
        return [f"replay failed: {exc}"]

    failures.extend(verify_result_shas(run_real, records))

    replayed_hash = ssd_state_hash(state)
    last_event_hash = records[-1].event_hash if records else None

    fs_path = run_real / "final_state.json"
    if not fs_path.is_file():
        failures.append("final_state.json is missing")
    else:
        try:
            fs: dict[str, Any] = json.loads(fs_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            failures.append(f"final_state.json unreadable: {exc}")
        else:
            if fs.get("ssd_hash") != replayed_hash:
                failures.append(
                    f"final_state.json ssd_hash mismatch: expected {replayed_hash}, got {fs.get('ssd_hash')}"
                )
            if fs.get("events") != len(records):
                failures.append(
                    f"final_state.json events count mismatch: expected {len(records)}, got {fs.get('events')}"
                )
            if fs.get("last_event_hash") != last_event_hash:
                failures.append(
                    f"final_state.json last_event_hash mismatch: expected {last_event_hash}, got {fs.get('last_event_hash')}"
                )

    actual_outcomes = {pid: bp.outcome.value for pid, bp in state.blueprints.items()}
    for pid, exp in sorted(expected.items()):
        if pid not in actual_outcomes:
            failures.append(f"missing expected problem {pid} (expected {exp})")
        elif actual_outcomes[pid] != exp:
            failures.append(f"problem {pid} outcome mismatch: expected {exp}, got {actual_outcomes[pid]}")
    for pid in sorted(actual_outcomes):
        if pid not in expected:
            failures.append(f"unexpected extra problem {pid} (outcome {actual_outcomes[pid]})")

    archive = ArchiveStore(run_real)
    violations = archive.read_violations()
    if len(violations) > allowed_violations:
        failures.append(
            f"violations.jsonl has {len(violations)} violation(s) (allowed: {allowed_violations})"
        )

    calls = archive.read_call_logs()
    for call in calls:
        if call.exit == CallExit.VIOLATION:
            failures.append(f"call {call.call_id} exited with violation")

        prompt_file = run_real / call.instruction.prompt_path
        if not prompt_file.is_file():
            failures.append(f"call {call.call_id}: missing archived prompt {call.instruction.prompt_path}")
        else:
            actual_p_sha = sha256_file(prompt_file)
            if actual_p_sha != call.instruction.prompt_sha:
                failures.append(
                    f"call {call.call_id}: archived prompt sha mismatch "
                    f"(expected {call.instruction.prompt_sha}, got {actual_p_sha})"
                )

        output_file = run_real / call.output.path
        if not output_file.is_file():
            failures.append(f"call {call.call_id}: missing archived output {call.output.path}")
        else:
            actual_o_sha = sha256_file(output_file)
            if actual_o_sha != call.output.sha:
                failures.append(
                    f"call {call.call_id}: archived output sha mismatch "
                    f"(expected {call.output.sha}, got {actual_o_sha})"
                )

    return failures
