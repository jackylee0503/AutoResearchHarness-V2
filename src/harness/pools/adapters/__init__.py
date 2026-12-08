"""CLI adapters (mock, claude, codex, gemini)."""

from harness.pools.adapters.base import NULL_TOKENS, Adapter, AdapterResult
from harness.pools.adapters.claude import ClaudeAdapter
from harness.pools.adapters.codex import CodexAdapter
from harness.pools.adapters.gemini import GeminiAdapter
from harness.pools.adapters.mock import MockAdapter, MockScriptExhausted

ADAPTER_KINDS: dict[str, type] = {
    "claude": ClaudeAdapter,
    "codex": CodexAdapter,
    "gemini": GeminiAdapter,
}

__all__ = [
    "ADAPTER_KINDS",
    "NULL_TOKENS",
    "Adapter",
    "AdapterResult",
    "ClaudeAdapter",
    "CodexAdapter",
    "GeminiAdapter",
    "MockAdapter",
    "MockScriptExhausted",
]
