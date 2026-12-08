"""CLI adapters. Real adapters (codex, gemini, claude) land in Phase 4."""

from harness.pools.adapters.base import NULL_TOKENS, Adapter, AdapterResult
from harness.pools.adapters.mock import MockAdapter, MockScriptExhausted

__all__ = ["NULL_TOKENS", "Adapter", "AdapterResult", "MockAdapter", "MockScriptExhausted"]
