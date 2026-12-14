"""Phase 4: quota-aware routing with rate-limit fallback that never breaks cross-validation.

Contract (`harness.pools.router`):
- `Router(role_pools, adapters, cross_validation=CrossValidation(), quota=QuotaPolicy(), clock=time.monotonic)`
  `role_pools[role]` is a pool name or an ordered candidate list. A plain name is a 1-list, so the
  Phase 2 pool files keep working. At build time some full assignment must satisfy every §3.3
  constraint, else `PoolConfigError`.
- `QuotaPolicy(stop_below_fraction=0.05, personal_account_stop_below_fraction=0.25,
  personal_pools=frozenset(), backoff_initial_s=60.0, backoff_max_s=3600.0)`.
- `begin_cycle()` forgets which pool each role used. Constraints hold within one cycle.
- `adapter_for(role) -> (pool, adapter)` picks, among the role's available candidates, the one with
  the highest remaining quota (unknown = 1.0; ties keep list order) such that the pools already used
  this cycle plus some completion for the roles not yet called still satisfy the constraints. The
  lookahead uses the configured candidate lists (cooldowns end; a later role is checked when it is
  called). A role called again in the same cycle keeps its pool while that pool is available.
- `report_quota(pool, remaining_fraction)`: below the floor (personal pools: the personal floor)
  the pool is skipped.
- `report_rate_limited(pool, retry_after_s=None)`: the pool cools down for `retry_after_s`, or with
  exponential backoff (initial, ×2 per consecutive limit, capped). `report_ok(pool)` resets it.
- No candidate available → `NoPoolAvailable` with `.wait_s` (earliest cooldown end, or None if
  only quota floors block). The router never relaxes a constraint to find a pool.
- `AgentCaller`: on `RATE_LIMITED` it logs that call, reports it to the router, and retries the
  same prompt on the fallback pool. `NoPoolAvailable` propagates to the runner.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from harness.core.schemas import CallExit, InputLayer, RoleKind
from harness.memory.archive import ArchiveStore
from harness.pools import router as R
from harness.pools.adapters.mock import MockAdapter
from harness.pools.router import PoolConfigError, Router, load_router

# Phase 4 names are looked up at test time so that, until they exist, these tests fail one by one
# instead of breaking collection for the whole suite.

PROMPTS = Path(__file__).parents[1] / "prompts"
CYCLE_ORDER = [
    RoleKind.SCHEDULER, RoleKind.PAPER_SKETCH_A, RoleKind.PAPER_SKETCH_B,
    RoleKind.PAPER_ATTACK_A, RoleKind.PAPER_ATTACK_B, RoleKind.REDTEAM, RoleKind.LEAN,
]


class Clock:
    def __init__(self) -> None:
        self.t = 1000.0

    def __call__(self) -> float:
        return self.t


def adapters(*names: str) -> dict[str, MockAdapter]:
    return {n: MockAdapter(n, {}) for n in names}


def roles(**overrides: list[str] | str) -> dict[RoleKind, list[str] | str]:
    base: dict[RoleKind, list[str] | str] = {
        RoleKind.SCHEDULER: ["a", "c"],
        RoleKind.PAPER_SKETCH_A: ["a", "b", "c", "d"],
        RoleKind.PAPER_ATTACK_A: ["a", "b", "c", "d"],
        RoleKind.PAPER_SKETCH_B: ["b", "a", "c", "d"],
        RoleKind.PAPER_ATTACK_B: ["b", "a", "c", "d"],
        RoleKind.REDTEAM: ["c", "d", "a", "b"],
        RoleKind.LEAN: ["b", "d"],
    }
    base.update({RoleKind(k.replace("_", ".", 1) if k.startswith("paper_") else k): v
                 for k, v in overrides.items()})
    return base


def run_cycle(router: Router) -> dict[RoleKind, str]:
    router.begin_cycle()
    return {role: router.adapter_for(role)[0] for role in CYCLE_ORDER}


def assert_cross_validated(used: dict[RoleKind, str]) -> None:
    a, b = used[RoleKind.PAPER_SKETCH_A], used[RoleKind.PAPER_SKETCH_B]
    assert a != b
    assert used[RoleKind.REDTEAM] not in (a, b)
    assert used[RoleKind.LEAN] != used[RoleKind.SCHEDULER]


# ---------------------------------------------------------------- build-time validation

def test_plain_names_still_work_as_single_candidates() -> None:
    r = {role: (p[0] if isinstance(p, list) else p) for role, p in roles().items()}
    used = run_cycle(Router(r, adapters("a", "b", "c", "d")))
    assert used[RoleKind.SCHEDULER] == "a" and used[RoleKind.REDTEAM] == "c"


def test_unsatisfiable_candidate_lists_are_rejected_at_build() -> None:
    with pytest.raises(PoolConfigError):
        Router(roles(paper_sketchA=["a"], paper_sketchB=["a"]), adapters("a", "b", "c", "d"))
    with pytest.raises(PoolConfigError):
        Router(roles(redteam=["a", "b"], paper_sketchA=["a"], paper_sketchB=["b"]),
               adapters("a", "b", "c", "d"))


def test_undefined_candidate_pool_is_rejected() -> None:
    with pytest.raises(PoolConfigError, match="undefined"):
        Router(roles(lean=["b", "zzz"]), adapters("a", "b", "c", "d"))


# ---------------------------------------------------------------- quota preference

def test_default_assignment_follows_list_order_and_constraints() -> None:
    used = run_cycle(Router(roles(), adapters("a", "b", "c", "d"), clock=Clock()))
    assert used == {
        RoleKind.SCHEDULER: "a", RoleKind.PAPER_SKETCH_A: "a", RoleKind.PAPER_SKETCH_B: "b",
        RoleKind.PAPER_ATTACK_A: "a", RoleKind.PAPER_ATTACK_B: "b", RoleKind.REDTEAM: "c",
        RoleKind.LEAN: "b",
    }


def test_prefers_pool_with_more_remaining_quota() -> None:
    router = Router(roles(), adapters("a", "b", "c", "d"), clock=Clock())
    for pool, left in {"a": 0.30, "b": 0.90, "c": 0.50, "d": 0.40}.items():
        router.report_quota(pool, left)
    used = run_cycle(router)
    assert used[RoleKind.PAPER_SKETCH_A] == "b"  # b has more quota left than a
    assert_cross_validated(used)


def test_lookahead_keeps_later_roles_feasible() -> None:
    # Greedy would give the scheduler 'a' (more quota), leaving lean (only 'a') nowhere to go.
    r = roles(scheduler=["a", "c"], lean=["a"])
    router = Router(r, adapters("a", "b", "c", "d"), clock=Clock())
    router.report_quota("a", 0.9)
    router.report_quota("c", 0.5)
    used = run_cycle(router)
    assert used[RoleKind.SCHEDULER] == "c" and used[RoleKind.LEAN] == "a"


def test_pool_below_quota_floor_is_skipped() -> None:
    router = Router(roles(), adapters("a", "b", "c", "d"), quota=R.QuotaPolicy(stop_below_fraction=0.05),
                    clock=Clock())
    router.report_quota("c", 0.04)
    used = run_cycle(router)
    assert "c" not in used.values()
    assert used[RoleKind.REDTEAM] == "d"


def test_personal_account_uses_stricter_floor() -> None:
    quota = R.QuotaPolicy(stop_below_fraction=0.05, personal_account_stop_below_fraction=0.25,
                        personal_pools=frozenset({"c"}))
    router = Router(roles(), adapters("a", "b", "c", "d"), quota=quota, clock=Clock())
    router.report_quota("c", 0.20)
    router.report_quota("d", 0.20)  # not personal: 0.20 is above the 0.05 floor
    used = run_cycle(router)
    assert used[RoleKind.REDTEAM] == "d"


# ---------------------------------------------------------------- rate limits

def test_rate_limited_pool_falls_back_without_breaking_constraints() -> None:
    router = Router(roles(), adapters("a", "b", "c", "d"), clock=Clock())
    router.begin_cycle()
    assert router.adapter_for(RoleKind.SCHEDULER)[0] == "a"
    assert router.adapter_for(RoleKind.PAPER_SKETCH_A)[0] == "a"
    router.report_rate_limited("b")
    # sketchB's list is [b, a, c, d]; 'a' is free quota-wise but already sketchA's pool this cycle.
    assert router.adapter_for(RoleKind.PAPER_SKETCH_B)[0] == "c"
    # redteam must now avoid both sketch pools (a, c) → d.
    assert router.adapter_for(RoleKind.REDTEAM)[0] == "d"
    assert router.adapter_for(RoleKind.LEAN)[0] == "d"


def test_role_keeps_its_pool_within_a_cycle_while_available() -> None:
    router = Router(roles(), adapters("a", "b", "c", "d"), clock=Clock())
    router.begin_cycle()
    first = router.adapter_for(RoleKind.LEAN)[0]
    router.report_quota("d", 1.0)
    router.report_quota(first, 0.5)
    assert router.adapter_for(RoleKind.LEAN)[0] == first  # Lean retry stays put


def test_backoff_doubles_caps_and_resets() -> None:
    clock = Clock()
    quota = R.QuotaPolicy(backoff_initial_s=60, backoff_max_s=200)
    router = Router(roles(redteam=["c", "d"]), adapters("a", "b", "c", "d"), quota=quota, clock=clock)

    def redteam_pool() -> str:
        router.begin_cycle()
        router.adapter_for(RoleKind.PAPER_SKETCH_A)
        router.adapter_for(RoleKind.PAPER_SKETCH_B)
        return router.adapter_for(RoleKind.REDTEAM)[0]

    router.report_rate_limited("c")
    clock.t += 59
    assert redteam_pool() == "d"
    clock.t += 2
    assert redteam_pool() == "c"  # 60 s cooldown over

    router.report_rate_limited("c")  # second in a row → 120 s
    clock.t += 119
    assert redteam_pool() == "d"
    clock.t += 2
    assert redteam_pool() == "c"

    router.report_rate_limited("c")  # would be 240 s, capped at 200 s
    clock.t += 201
    assert redteam_pool() == "c"

    router.report_ok("c")
    router.report_rate_limited("c")  # reset → back to 60 s
    clock.t += 61
    assert redteam_pool() == "c"


def test_retry_after_overrides_backoff() -> None:
    clock = Clock()
    router = Router(roles(redteam=["c", "d"]), adapters("a", "b", "c", "d"), clock=clock)
    router.report_rate_limited("c", retry_after_s=300)
    clock.t += 299
    router.begin_cycle()
    router.adapter_for(RoleKind.PAPER_SKETCH_A)
    router.adapter_for(RoleKind.PAPER_SKETCH_B)
    assert router.adapter_for(RoleKind.REDTEAM)[0] == "d"


def test_no_pool_available_reports_wait_instead_of_relaxing_constraints() -> None:
    clock = Clock()
    router = Router(roles(), adapters("a", "b", "c", "d"), clock=clock)  # redteam: [c, d, a, b]
    router.report_rate_limited("c", retry_after_s=100)
    router.report_rate_limited("d", retry_after_s=40)
    router.begin_cycle()
    assert router.adapter_for(RoleKind.PAPER_SKETCH_A)[0] == "a"
    # Second sketch refuses to steal 'b' from REDTEAM and reports the shortest REDTEAM cooldown.
    with pytest.raises(R.NoPoolAvailable) as exc:
        router.adapter_for(RoleKind.PAPER_SKETCH_B)
    assert exc.value.wait_s == pytest.approx(40)
    # REDTEAM can now succeed on 'b' without breaking cross-validation (2-pool graceful degrade).
    assert router.adapter_for(RoleKind.REDTEAM)[0] == "b"


def test_quota_exhaustion_alone_gives_no_wait_hint() -> None:
    router = Router(roles(redteam=["c"]), adapters("a", "b", "c", "d"), clock=Clock())
    router.report_quota("c", 0.0)
    router.begin_cycle()
    with pytest.raises(R.NoPoolAvailable) as exc:
        router.adapter_for(RoleKind.REDTEAM)
    assert exc.value.wait_s is None


# ---------------------------------------------------------------- pool file

def test_pool_file_accepts_candidate_lists_and_quota_block(tmp_path: Path) -> None:
    (tmp_path / "s.json").write_text("{}")
    data = {
        "pools": {n: {"adapter": "mock", "script": "s.json"} for n in "abcd"} | {
            "c": {"adapter": "mock", "script": "s.json", "personal": True}},
        "roles": {r.value: p for r, p in roles().items()},
        "quota": {"stop_below_fraction": 0.05, "personal_account_stop_below_fraction": 0.25},
    }
    (tmp_path / "pools.json").write_text(json.dumps(data))
    router = load_router(tmp_path / "pools.json")
    assert router.quota.personal_pools == frozenset({"c"})
    assert router.quota.personal_account_stop_below_fraction == 0.25
    assert_cross_validated(run_cycle(router))


# ---------------------------------------------------------------- AgentCaller integration

def _caller(tmp_path: Path, router: Router):
    from harness.agent_call import AgentCaller

    lean_proj = tmp_path / "lean_proj"
    lean_proj.mkdir()
    return AgentCaller(run_id="r", harness_sha="test", archive=ArchiveStore(tmp_path / "run"),
                       router=router, prompts_dir=PROMPTS, lean_proj=lean_proj)


def test_agent_caller_retries_rate_limited_call_on_fallback_pool(tmp_path: Path) -> None:
    pools = {
        "a": MockAdapter("a", {"paper.sketchA": ["sketch from a"]}),
        "b": MockAdapter("b", {"paper.sketchB": [{"exit": "rate_limited", "stdout": "429"}]}),
        "c": MockAdapter("c", {"paper.sketchB": ["sketch from c"]}),
        "d": MockAdapter("d", {}),
    }
    router = Router(roles(), pools, clock=Clock())
    caller = _caller(tmp_path, router)
    router.begin_cycle()
    call = caller.bind(cycle=1, pid="P1", node="P1.root")

    assert call(RoleKind.PAPER_SKETCH_A, "paper_sketch", InputLayer.DRAM, {"x": 1}, str) == "sketch from a"
    assert call(RoleKind.PAPER_SKETCH_B, "paper_sketch", InputLayer.DRAM, {"x": 1}, str) == "sketch from c"

    logs = ArchiveStore(tmp_path / "run").read_call_logs()
    assert [(c.role.value, c.pool, c.exit) for c in logs] == [
        ("paper.sketchA", "a", CallExit.OK),
        ("paper.sketchB", "b", CallExit.RATE_LIMITED),
        ("paper.sketchB", "c", CallExit.OK),
    ]
    assert logs[1].instruction.prompt_sha == logs[2].instruction.prompt_sha  # same prompt retried
    assert ArchiveStore(tmp_path / "run").read_violations() == []  # rate limit is not a violation


def test_agent_caller_propagates_no_pool_available(tmp_path: Path) -> None:
    pools = {
        "a": MockAdapter("a", {"paper.sketchA": ["s"]}),
        "b": MockAdapter("b", {"paper.sketchB": [{"exit": "rate_limited"}]}),
        "c": MockAdapter("c", {}),
        "d": MockAdapter("d", {}),
    }
    router = Router(roles(paper_sketchB=["b", "a"]), pools, clock=Clock())
    caller = _caller(tmp_path, router)
    router.begin_cycle()
    call = caller.bind(cycle=1, pid="P1", node="P1.root")
    call(RoleKind.PAPER_SKETCH_A, "paper_sketch", InputLayer.DRAM, {}, str)
    with pytest.raises(R.NoPoolAvailable):
        call(RoleKind.PAPER_SKETCH_B, "paper_sketch", InputLayer.DRAM, {}, str)


# ---------------------------------------------------------------- unattended survival

def test_agent_caller_waits_out_a_cooldown_when_allowed(tmp_path: Path) -> None:
    from harness.agent_call import AgentCaller

    clock = Clock()
    pools = {
        "a": MockAdapter("a", {"paper.sketchA": ["s"]}),
        "b": MockAdapter("b", {"paper.sketchB": [{"exit": "rate_limited"}, "late sketch"]}),
        "c": MockAdapter("c", {}),
        "d": MockAdapter("d", {}),
    }
    router = Router(roles(paper_sketchB=["b", "a"]), pools, clock=clock)
    naps: list[float] = []

    def sleep(seconds: float) -> None:
        naps.append(seconds)
        clock.t += seconds

    lean_proj = tmp_path / "lean_proj"
    lean_proj.mkdir()
    caller = AgentCaller(run_id="r", harness_sha="test", archive=ArchiveStore(tmp_path / "run"),
                         router=router, prompts_dir=PROMPTS, lean_proj=lean_proj,
                         pool_wait_max_s=600.0, sleep=sleep)
    router.begin_cycle()
    call = caller.bind(cycle=1, pid="P1", node="P1.root")
    call(RoleKind.PAPER_SKETCH_A, "paper_sketch", InputLayer.DRAM, {}, str)
    assert call(RoleKind.PAPER_SKETCH_B, "paper_sketch", InputLayer.DRAM, {}, str) == "late sketch"
    assert naps and sum(naps) <= 600.0


def test_agent_caller_gives_up_waiting_at_the_cap(tmp_path: Path) -> None:
    from harness.agent_call import AgentCaller

    clock = Clock()
    pools = {
        "a": MockAdapter("a", {"paper.sketchA": ["s"]}),
        "b": MockAdapter("b", {"paper.sketchB": [{"exit": "rate_limited"}] * 20}),
        "c": MockAdapter("c", {}),
        "d": MockAdapter("d", {}),
    }
    router = Router(roles(paper_sketchB=["b", "a"]), pools, clock=clock)

    def sleep(seconds: float) -> None:
        clock.t += seconds

    lean_proj = tmp_path / "lean_proj"
    lean_proj.mkdir()
    caller = AgentCaller(run_id="r", harness_sha="test", archive=ArchiveStore(tmp_path / "run"),
                         router=router, prompts_dir=PROMPTS, lean_proj=lean_proj,
                         pool_wait_max_s=300.0, sleep=sleep)
    router.begin_cycle()
    call = caller.bind(cycle=1, pid="P1", node="P1.root")
    call(RoleKind.PAPER_SKETCH_A, "paper_sketch", InputLayer.DRAM, {}, str)
    with pytest.raises(R.NoPoolAvailable):
        call(RoleKind.PAPER_SKETCH_B, "paper_sketch", InputLayer.DRAM, {}, str)


def test_dead_pool_trips_after_repeated_hard_failures_and_falls_back(tmp_path: Path) -> None:
    from harness.roles.common import AgentCallError

    dead = {"exit": "schema_error", "stdout": ""}
    pools = {
        "a": MockAdapter("a", {"paper.sketchB": ["sketch from a"]}),
        "b": MockAdapter("b", {"paper.sketchB": [dead, dead, dead]}),
        "c": MockAdapter("c", {}),
        "d": MockAdapter("d", {}),
    }
    router = Router(roles(), pools, clock=Clock())
    caller = _caller(tmp_path, router)
    for cycle in (1, 2):  # below the threshold a hard failure still fails the call
        router.begin_cycle()
        with pytest.raises(AgentCallError):
            caller.bind(cycle=cycle, pid="P1", node="P1.root")(
                RoleKind.PAPER_SKETCH_B, "paper_sketch", InputLayer.DRAM, {}, str)
    router.begin_cycle()
    out = caller.bind(cycle=3, pid="P1", node="P1.root")(
        RoleKind.PAPER_SKETCH_B, "paper_sketch", InputLayer.DRAM, {}, str)
    assert out == "sketch from a"
