"""Memory hierarchy (HDD, SSD, DRAM, Cache, Register) and event sourcing (§5)."""

from harness.memory.archive import ArchiveStore, load_prompt_template
from harness.memory.events import EventStore, HashChainError
from harness.memory.layers import CacheStore, DRAMStore, build_register_packet
from harness.memory.ssd import (
    SSDState,
    SSDTamperError,
    apply_event,
    build_scheduler_view,
    ssd_state_hash,
    verify_ssd_on_disk,
    write_ssd_projection,
)

__all__ = [
    "ArchiveStore",
    "CacheStore",
    "DRAMStore",
    "EventStore",
    "HashChainError",
    "SSDState",
    "SSDTamperError",
    "apply_event",
    "build_register_packet",
    "build_scheduler_view",
    "load_prompt_template",
    "ssd_state_hash",
    "verify_ssd_on_disk",
    "write_ssd_projection",
]
