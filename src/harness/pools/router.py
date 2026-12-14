"""Role → pool routing with cross-validation constraints and quota/rate-limit fallback (§3.3, design §4).

Every role has an ordered candidate pool list (a plain string is treated as a 1-element list).
Within a cycle, cross-validation constraints are never relaxed: when a pool hits its quota floor or
is cooling down from a rate limit, the router falls back to another candidate that keeps a valid
completion for the remaining roles. If none is available, `NoPoolAvailable` is raised with an
optional `wait_s` hint.
"""

from __future__ import annotations

import json
import threading
import time
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from harness.core.schemas import RoleKind
from harness.pools.adapters import ADAPTER_KINDS
from harness.pools.adapters.base import Adapter
from harness.pools.adapters.mock import MockAdapter

_CONSTRAINED_ROLES = (
    RoleKind.SCHEDULER,
    RoleKind.PAPER_SKETCH_A,
    RoleKind.PAPER_SKETCH_B,
    RoleKind.REDTEAM,
    RoleKind.LEAN,
)


class PoolConfigError(ValueError):
    """The pool file is malformed or violates a cross-validation constraint."""


class NoPoolAvailable(RuntimeError):
    """No candidate pool is currently available without violating cross-validation."""

    def __init__(self, message: str, *, wait_s: float | None = None) -> None:
        super().__init__(message)
        self.wait_s = wait_s


@dataclass(frozen=True)
class CrossValidation:
    paper_sketch_distinct_pools: bool = True
    paper_redteam_exclude_sketch_pools: bool = True
    lean_exclude_scheduler_pool: bool = True


@dataclass(frozen=True)
class QuotaPolicy:
    stop_below_fraction: float = 0.05
    personal_account_stop_below_fraction: float = 0.25
    personal_pools: frozenset[str] = frozenset()
    backoff_initial_s: float = 60.0
    backoff_max_s: float = 3600.0
    hard_failure_threshold: int = 3

    def floor_for(self, pool: str) -> float:
        if pool in self.personal_pools:
            return self.personal_account_stop_below_fraction
        return self.stop_below_fraction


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


def _partial_ok(fixed: dict[RoleKind, str], cv: CrossValidation) -> bool:
    a = fixed.get(RoleKind.PAPER_SKETCH_A)
    b = fixed.get(RoleKind.PAPER_SKETCH_B)
    if cv.paper_sketch_distinct_pools and a is not None and b is not None and a == b:
        return False
    red = fixed.get(RoleKind.REDTEAM)
    if cv.paper_redteam_exclude_sketch_pools and red is not None:
        if a is not None and red == a:
            return False
        if b is not None and red == b:
            return False
    lean = fixed.get(RoleKind.LEAN)
    sched = fixed.get(RoleKind.SCHEDULER)
    return not (cv.lean_exclude_scheduler_pool and lean is not None and sched is not None and lean == sched)


def _has_completion(
    fixed: dict[RoleKind, str],
    candidates: dict[RoleKind, list[str]],
    cv: CrossValidation,
) -> bool:
    if not _partial_ok(fixed, cv):
        return False
    for role in _CONSTRAINED_ROLES:
        if role not in fixed:
            for pool in candidates[role]:
                if _has_completion({**fixed, role: pool}, candidates, cv):
                    return True
            return False
    return True


@dataclass
class Router:
    role_pools: dict[RoleKind, list[str] | str]
    adapters: dict[str, Adapter]
    cross_validation: CrossValidation = field(default_factory=CrossValidation)
    quota: QuotaPolicy = field(default_factory=QuotaPolicy)
    clock: Callable[[], float] = time.monotonic

    _candidates: dict[RoleKind, list[str]] = field(init=False, repr=False)
    _cycle_assigned: dict[RoleKind, str] = field(init=False, repr=False, default_factory=dict)
    _quota_remaining: dict[str, float] = field(init=False, repr=False, default_factory=dict)
    _cooldown_until: dict[str, float] = field(init=False, repr=False, default_factory=dict)
    _consecutive_limits: dict[str, int] = field(init=False, repr=False, default_factory=dict)
    _consecutive_hard: dict[str, int] = field(init=False, repr=False, default_factory=dict)
    _lock: threading.RLock = field(init=False, repr=False, default_factory=threading.RLock)

    def __post_init__(self) -> None:
        errors: list[str] = []
        missing = [r.value for r in RoleKind if r not in self.role_pools]
        if missing:
            errors.append(f"roles without a pool: {missing}")

        normalized: dict[RoleKind, list[str]] = {}
        for role, spec in self.role_pools.items():
            if isinstance(spec, str):
                cand = [spec]
            elif isinstance(spec, list) and spec and all(isinstance(p, str) for p in spec):
                cand = list(spec)
            else:
                errors.append(f"role {role.value!r} must map to a pool name or non-empty list")
                continue
            normalized[role] = cand

        unknown = sorted({p for ps in normalized.values() for p in ps if p not in self.adapters})
        if unknown:
            errors.append(f"roles routed to undefined pools: {unknown}")

        if not missing and not errors:
            if all(len(ps) == 1 for ps in normalized.values()):
                single = {r: ps[0] for r, ps in normalized.items()}
                errors.extend(constraint_errors(single, self.cross_validation))
            elif not _has_completion({}, normalized, self.cross_validation):
                errors.append("no candidate assignment satisfies cross-validation constraints")

        if errors:
            raise PoolConfigError("; ".join(errors))

        self._candidates = normalized
        self._cycle_assigned = {}
        self._quota_remaining = {}
        self._cooldown_until = {}
        self._consecutive_limits = {}
        self._consecutive_hard = {}

    def begin_cycle(self) -> None:
        """Reset per-cycle role→pool assignments."""
        with self._lock:
            self._cycle_assigned.clear()

    def report_quota(self, pool: str, remaining_fraction: float) -> None:
        with self._lock:
            self._quota_remaining[pool] = float(remaining_fraction)

    def report_rate_limited(self, pool: str, retry_after_s: float | None = None) -> None:
        with self._lock:
            now = self.clock()
            count = self._consecutive_limits.get(pool, 0) + 1
            self._consecutive_limits[pool] = count
            if retry_after_s is not None:
                wait = max(0.0, float(retry_after_s))
            else:
                wait = min(self.quota.backoff_max_s, self.quota.backoff_initial_s * (2 ** (count - 1)))
            self._cooldown_until[pool] = max(self._cooldown_until.get(pool, 0.0), now + wait)

    def report_hard_failure(self, pool: str) -> bool:
        """A call died without usable output for a reason other than a rate limit or a timeout
        (CLI crash, expired login, retired model). After `hard_failure_threshold` in a row the pool
        is treated as down: it cools off like a rate-limited pool, so the next call falls back.
        Returns whether the pool tripped."""
        with self._lock:
            count = self._consecutive_hard.get(pool, 0) + 1
            self._consecutive_hard[pool] = count
            if count < self.quota.hard_failure_threshold:
                return False
        self.report_rate_limited(pool)
        return True

    def report_ok(self, pool: str) -> None:
        with self._lock:
            self._consecutive_limits[pool] = 0
            self._consecutive_hard[pool] = 0
            self._cooldown_until.pop(pool, None)

    def _quota_ok(self, pool: str) -> bool:
        remaining = self._quota_remaining.get(pool, 1.0)
        return remaining >= self.quota.floor_for(pool)

    def _cooldown_remaining(self, pool: str, now: float) -> float:
        until = self._cooldown_until.get(pool, 0.0)
        return max(0.0, until - now)

    def _leaves_active_redteam(self, fixed: dict[RoleKind, str], now: float) -> bool:
        """True if at least one active (non-cooling, quota-ok) pool remains for REDTEAM."""
        if not self.cross_validation.paper_redteam_exclude_sketch_pools:
            return True
        excluded = {
            p for r, p in fixed.items()
            if r in (RoleKind.PAPER_SKETCH_A, RoleKind.PAPER_SKETCH_B)
        }
        return any(
            p not in excluded and self._quota_ok(p) and self._cooldown_remaining(p, now) <= 0.0
            for p in self._candidates[RoleKind.REDTEAM]
        )

    def adapter_for(self, role: RoleKind) -> tuple[str, Adapter]:
        with self._lock:
            now = self.clock()
            prev = self._cycle_assigned.get(role)
            if prev is not None and self._quota_ok(prev) and self._cooldown_remaining(prev, now) <= 0.0:
                return prev, self.adapters[prev]

            other_fixed = {r: p for r, p in self._cycle_assigned.items() if r != role}
            other_sketch_fixed = (
                (role == RoleKind.PAPER_SKETCH_B and RoleKind.PAPER_SKETCH_A in other_fixed)
                or (role == RoleKind.PAPER_SKETCH_A and RoleKind.PAPER_SKETCH_B in other_fixed)
            )
            eligible: list[tuple[float, int, str]] = []
            cooling_waits: list[float] = []

            for idx, pool in enumerate(self._candidates[role]):
                tentative = {**other_fixed, role: pool}
                if not _has_completion(tentative, self._candidates, self.cross_validation):
                    continue
                if not self._quota_ok(pool):
                    continue
                cd = self._cooldown_remaining(pool, now)
                if cd > 0.0:
                    cooling_waits.append(cd)
                    continue
                if other_sketch_fixed and not self._leaves_active_redteam(tentative, now):
                    # Don't let the 2nd sketch steal the last active pool from REDTEAM;
                    # paper.py will gracefully degrade to 1-sketch mode.
                    excluded = {
                        p for r, p in tentative.items()
                        if r in (RoleKind.PAPER_SKETCH_A, RoleKind.PAPER_SKETCH_B)
                    }
                    rt_waits = [
                        self._cooldown_remaining(p, now)
                        for p in self._candidates[RoleKind.REDTEAM]
                        if p not in excluded and self._quota_ok(p) and self._cooldown_remaining(p, now) > 0.0
                    ]
                    if rt_waits:
                        cooling_waits.append(min(rt_waits))
                    continue
                eligible.append((self._quota_remaining.get(pool, 1.0), idx, pool))

            if not eligible:
                wait_s = min(cooling_waits) if cooling_waits else None
                raise NoPoolAvailable(
                    f"no pool available for role {role.value!r} without breaking cross-validation",
                    wait_s=wait_s,
                )

            _, _, chosen = max(eligible, key=lambda item: (item[0], -item[1]))
            self._cycle_assigned[role] = chosen
            return chosen, self.adapters[chosen]


def _build_adapter(name: str, spec: dict[str, Any], base_dir: Path) -> Adapter:
    kind = spec.get("adapter")
    if kind == "mock":
        script = spec.get("script")
        if not isinstance(script, str):
            raise PoolConfigError(f"mock pool {name!r} needs a 'script' path")
        return MockAdapter.from_file(name, (base_dir / script).resolve())
    if kind in ADAPTER_KINDS:
        model = spec.get("model")
        if not isinstance(model, str) or not model.strip():
            raise PoolConfigError(f"pool {name!r} ({kind}) needs a non-empty 'model'")
        command = spec.get("command")
        if command is not None and not (
            isinstance(command, list) and all(isinstance(c, str) for c in command)
        ):
            raise PoolConfigError(f"pool {name!r}: 'command' must be a list of strings")
        return ADAPTER_KINDS[kind](name, model=model, command=command)
    raise PoolConfigError(f"pool {name!r}: unknown adapter {kind!r}")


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
    cv_raw = {k: v for k, v in data.get("cross_validation", {}).items() if not k.startswith("_")}
    cv = CrossValidation(**cv_raw)
    quota_raw = {k: v for k, v in data.get("quota", {}).items() if not k.startswith("_")}
    personal_pools = frozenset(name for name, spec in pools.items() if spec.get("personal"))
    quota = QuotaPolicy(**quota_raw, personal_pools=personal_pools)
    return Router(role_pools=role_pools, adapters=adapters, cross_validation=cv, quota=quota)
