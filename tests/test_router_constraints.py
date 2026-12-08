"""Cross-validation constraints are enforced when the router is built (§3.3)."""

from __future__ import annotations

import pytest

from harness.core.schemas import RoleKind
from harness.pools.adapters.mock import MockAdapter
from harness.pools.router import PoolConfigError, Router

GOOD = {
    RoleKind.SCHEDULER: "a",
    RoleKind.PAPER_SKETCH_A: "a",
    RoleKind.PAPER_ATTACK_A: "a",
    RoleKind.PAPER_SKETCH_B: "b",
    RoleKind.PAPER_ATTACK_B: "b",
    RoleKind.REDTEAM: "c",
    RoleKind.LEAN: "b",
}
ADAPTERS = {name: MockAdapter(name, {}) for name in "abc"}


def test_valid_routing_builds() -> None:
    pool, adapter = Router(dict(GOOD), ADAPTERS).adapter_for(RoleKind.REDTEAM)
    assert pool == "c" and adapter.name == "c"


@pytest.mark.parametrize(
    ("override", "message"),
    [
        ({RoleKind.PAPER_SKETCH_B: "a"}, "share pool"),
        ({RoleKind.REDTEAM: "b"}, "also a sketch pool"),
        ({RoleKind.LEAN: "a"}, "lean and scheduler"),
        ({RoleKind.LEAN: "zzz"}, "undefined pools"),
    ],
)
def test_constraint_violations_are_rejected(override: dict, message: str) -> None:
    with pytest.raises(PoolConfigError, match=message):
        Router({**GOOD, **override}, ADAPTERS)


def test_missing_role_is_rejected() -> None:
    roles = dict(GOOD)
    del roles[RoleKind.REDTEAM]
    with pytest.raises(PoolConfigError, match="without a pool"):
        Router(roles, ADAPTERS)
