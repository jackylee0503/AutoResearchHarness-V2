"""HDD cold archive (append-only raw artifacts) and JSONL call/violation logs (§5.1, §7)."""

from __future__ import annotations

import json
import threading
from pathlib import Path

from harness.core.hashing import sha256_text
from harness.core.schemas import CallLog, ViolationRecord


def load_prompt_template(prompts_dir: Path, template_id: str) -> tuple[str, str]:
    """Load a versioned prompt markdown file and return (content, sha256)."""
    path = prompts_dir / f"{template_id}.md"
    if not path.is_file():
        raise FileNotFoundError(f"prompt template not found: {path}")
    text = path.read_text(encoding="utf-8")
    return text, sha256_text(text)


class ArchiveStore:
    """Append-only HDD storage plus logs/calls.jsonl and logs/violations.jsonl."""

    def __init__(self, run_dir: Path) -> None:
        self.run_dir = run_dir
        self.archive_dir = run_dir / "archive"
        self.calls_log_path = run_dir / "logs" / "calls.jsonl"
        self.violations_log_path = run_dir / "logs" / "violations.jsonl"
        self._lock = threading.Lock()
        self._next_id: int | None = None

    def _write_once(self, path: Path, content: str) -> tuple[str, str]:
        """Write an immutable archive file (fails if already exists). Returns (rel_path, sha256)."""
        path.parent.mkdir(parents=True, exist_ok=True)
        if path.exists():
            raise FileExistsError(f"append-only archive refuses overwrite: {path}")
        path.write_text(content, encoding="utf-8")
        rel = path.relative_to(self.run_dir).as_posix()
        return rel, sha256_text(content)

    def write_call_prompt(self, call_id: str, prompt_text: str) -> tuple[str, str]:
        return self._write_once(self.archive_dir / "calls" / f"{call_id}.prompt.txt", prompt_text)

    def write_call_output(self, call_id: str, output_text: str) -> tuple[str, str]:
        return self._write_once(self.archive_dir / "calls" / f"{call_id}.output.txt", output_text)

    def write_call_raw(self, call_id: str, raw_log: str) -> tuple[str, str]:
        return self._write_once(self.archive_dir / "calls" / f"{call_id}.raw.txt", raw_log)

    def next_call_id(self) -> str:
        """Next free call id, thread-safe and derived from the archive so it survives restarts."""
        with self._lock:
            if self._next_id is None:
                calls_dir = self.archive_dir / "calls"
                self._next_id = len(list(calls_dir.glob("*.prompt.txt"))) if calls_dir.is_dir() else 0
            self._next_id += 1
            return f"c{self._next_id:06d}"

    def write_paper_artifact(
        self, node_id: str, session_id: str, filename: str, content: str
    ) -> tuple[str, str]:
        return self._write_once(
            self.archive_dir / "paper" / node_id / session_id / filename, content
        )

    def write_gate_log(self, node_id: str, attempt: int, content: str) -> tuple[str, str]:
        return self._write_once(
            self.archive_dir / "gate" / node_id / f"{attempt}.log", content
        )

    def append_call_log(self, record: CallLog) -> None:
        with self._lock:
            self.calls_log_path.parent.mkdir(parents=True, exist_ok=True)
            with self.calls_log_path.open("a", encoding="utf-8") as fh:
                fh.write(json.dumps(record.to_dict(), sort_keys=True, ensure_ascii=False) + "\n")
                fh.flush()

    def read_call_logs(self) -> list[CallLog]:
        if not self.calls_log_path.is_file():
            return []
        return [
            CallLog.from_dict(json.loads(line))
            for line in self.calls_log_path.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]

    def append_violation(self, record: ViolationRecord) -> None:
        with self._lock:
            self.violations_log_path.parent.mkdir(parents=True, exist_ok=True)
            with self.violations_log_path.open("a", encoding="utf-8") as fh:
                fh.write(json.dumps(record.to_dict(), sort_keys=True, ensure_ascii=False) + "\n")
                fh.flush()

    def read_violations(self) -> list[ViolationRecord]:
        if not self.violations_log_path.is_file():
            return []
        return [
            ViolationRecord.from_dict(json.loads(line))
            for line in self.violations_log_path.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]
