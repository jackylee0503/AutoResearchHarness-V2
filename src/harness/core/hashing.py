"""Canonical JSON serialization and SHA-256 hashing utilities."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

GENESIS_HASH = "GENESIS"


def sha256_bytes(data: bytes) -> str:
    """Return lowercase hex SHA-256 digest of raw bytes."""
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    """Return lowercase hex SHA-256 digest of UTF-8 encoded text."""
    return sha256_bytes(text.encode("utf-8"))


def sha256_file(path: Path) -> str:
    """Return lowercase hex SHA-256 digest of a file's raw bytes."""
    return sha256_bytes(path.read_bytes())


def canonical_json(obj: Any) -> str:
    """Serialize obj into a deterministic JSON string for hashing."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def canonical_sha256(obj: Any) -> str:
    """Return SHA-256 digest of obj's canonical JSON representation."""
    return sha256_text(canonical_json(obj))


def compute_event_hash(event_dict: dict[str, Any]) -> str:
    """Compute the chain hash of an event dict (excluding 'event_hash')."""
    payload = {k: v for k, v in event_dict.items() if k != "event_hash"}
    return canonical_sha256(payload)
