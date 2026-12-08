"""Role → pool routing with cross-validation constraints (§3.3, design §4).

Quota-aware fallback lands with the real adapters (Phase 4); for now every role has exactly one
pool, and the constraints are checked once, when the router is built, so a bad pool file fails
before any call is made.
"""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from harness.core.schemas import RoleKind
from harness.pools.adapters.base import Adapter
from harness.pools.adapters.mock import MockAdapter


class PoolConfigError(ValueError):
    """The pool file is malformed or violates a cross-validation constraint."""


@dataclass(frozen=True)
class CrossValidation:
    paper_sketch_distinct_pools: bool = True
    paper_redteam_exclude_sketch_pools: bool = True
    lean_exclude_scheduler_pool: bool = True


def constraint_errors(role_pools: dict[RoleKind, str], cv: CrossValidation) -> list[str]:
    errors: list[str] = []
    missing = [r.value for r in RoleKind if r not in role_pools]
    if missing:
        errors.append(f"roles without a pool: {missing}")
        return errors
    a, b = role_pools[RoleKind.PAPER_SKETCH_A], role_pools[RoleKind.PAPER_SKETCH_B]
    if cv.paper_sketch_distinct_pools and a == b:
        errors.append(f"paper.sketchA and paper.sketchB share pool {a!r}")
    red = role_pools[RoleKind.REDTEAM]
    if cv.paper_redteam_exclude_sketch_pools and red in (a, b):
        errors.append(f"redteam pool {red!r} is also a sketch pool")
    lean, sched = role_pools[RoleKind.LEAN], role_pools[RoleKind.SCHEDULER]
    if cv.lean_exclude_scheduler_pool and lean == sched:
        errors.append(f"lean and scheduler share pool {lean!r}")
    return errors


@dataclass
class Router:
    role_pools: dict[RoleKind, str]
    adapters: dict[str, Adapter]
    cross_validation: CrossValidation = field(default_factory=CrossValidation)

    def __post_init__(self) -> None:
        errors = constraint_errors(self.role_pools, self.cross_validation)
        unknown = sorted({p for p in self.role_pools.values() if p not in self.adapters})
        if unknown:
            errors.append(f"roles routed to undefined pools: {unknown}")
        if errors:
            raise PoolConfigError("; ".join(errors))

    def adapter_for(self, role: RoleKind) -> tuple[str, Adapter]:
        pool = self.role_pools[role]
        return pool, self.adapters[pool]


def _build_adapter(name: str, spec: dict[str, Any], base_dir: Path) -> Adapter:
    kind = spec.get("adapter")
    if kind == "mock":
        script = spec.get("script")
        if not isinstance(script, str):
            raise PoolConfigError(f"mock pool {name!r} needs a 'script' path")
        return MockAdapter.from_file(name, (base_dir / script).resolve())
    raise PoolConfigError(f"pool {name!r}: adapter {kind!r} is not implemented yet (Phase 4)")


def load_router(path: Path) -> Router:
    data = json.loads(path.read_text(encoding="utf-8"))
    pools = data.get("pools")
    roles = data.get("roles")
    if not isinstance(pools, dict) or not isinstance(roles, dict):
        raise PoolConfigError("pool file needs 'pools' and 'roles' objects")
    try:
        role_pools = {RoleKind(r): p for r, p in roles.items()}
    except ValueError as exc:
        raise PoolConfigError(f"unknown role in 'roles': {exc}") from exc
    adapters = {name: _build_adapter(name, spec, path.parent) for name, spec in pools.items()}
    cv = CrossValidation(**data.get("cross_validation", {}))
    return Router(role_pools=role_pools, adapters=adapters, cross_validation=cv)
