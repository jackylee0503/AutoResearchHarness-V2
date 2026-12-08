"""Operational helpers for `harness init` and `harness preflight` (Phase 2 glue / Phase 5)."""

from __future__ import annotations

import json
from datetime import UTC, datetime
from pathlib import Path
from typing import Any

from harness.core.config import ProblemLockSpec, RunConfig, StopConditions
from harness.core.hashing import sha256_file
from harness.core.proc import run_process
from harness.pools.router import load_router


def git_repo_state(repo_dir: Path) -> tuple[str, bool]:
    """Return `(head_sha, is_dirty)` for a git repository."""
    head = run_process(["git", "-C", str(repo_dir), "rev-parse", "HEAD"], timeout_s=30.0)
    sha = head.stdout.strip() if head.returncode == 0 else "unknown"
    status = run_process(["git", "-C", str(repo_dir), "status", "--porcelain"], timeout_s=30.0)
    dirty = bool(status.stdout.strip()) if status.returncode == 0 else True
    return sha, dirty


def build_problem_locks(run_dir: Path) -> list[ProblemLockSpec]:
    """Scan `run_dir/problems/<pid>/` and hash all required locked inputs."""
    problems_dir = run_dir / "problems"
    if not problems_dir.is_dir():
        raise FileNotFoundError(f"problems directory missing: {problems_dir}")

    specs: list[ProblemLockSpec] = []
    for pdir in sorted(p for p in problems_dir.iterdir() if p.is_dir()):
        pid = pdir.name
        required = {
            "Target.lean": pdir / "Target.lean",
            "NonVacuity.lean": pdir / "NonVacuity.lean",
            "informal.md": pdir / "informal.md",
            "lit_brief.md": pdir / "lit_brief.md",
        }
        missing = [name for name, path in required.items() if not path.is_file()]
        if missing:
            raise FileNotFoundError(f"problem {pid} missing required files: {', '.join(missing)}")
        neg_path = pdir / "Negation.lean"
        specs.append(
            ProblemLockSpec(
                pid=pid,
                target_sha=sha256_file(required["Target.lean"]),
                negation_sha=sha256_file(neg_path) if neg_path.is_file() else None,
                non_vacuity_sha=sha256_file(required["NonVacuity.lean"]),
                informal_sha=sha256_file(required["informal.md"]),
                lit_brief_sha=sha256_file(required["lit_brief.md"]),
            )
        )
    if not specs:
        raise ValueError(f"no problem directories found in {problems_dir}")
    return specs


def verify_problem_locks(run_dir: Path, specs: list[ProblemLockSpec]) -> list[str]:
    """Check that every locked problem file on disk still matches its SHA in RunConfig."""
    errors: list[str] = []
    for spec in specs:
        pdir = run_dir / "problems" / spec.pid
        checks = [
            ("Target.lean", spec.target_sha),
            ("NonVacuity.lean", spec.non_vacuity_sha),
            ("informal.md", spec.informal_sha),
            ("lit_brief.md", spec.lit_brief_sha),
        ]
        for fname, expected in checks:
            fpath = pdir / fname
            if not fpath.is_file():
                errors.append(f"{spec.pid}/{fname}: missing")
            elif sha256_file(fpath) != expected:
                errors.append(f"{spec.pid}/{fname}: SHA mismatch")
        neg_path = pdir / "Negation.lean"
        if spec.negation_sha is not None:
            if not neg_path.is_file():
                errors.append(f"{spec.pid}/Negation.lean: missing")
            elif sha256_file(neg_path) != spec.negation_sha:
                errors.append(f"{spec.pid}/Negation.lean: SHA mismatch")
    return errors


def init_run_config(
    *,
    run_dir: Path,
    harness_repo: Path,
    stop_conditions_path: Path,
    run_id: str | None = None,
    gate_repo: Path | None = None,
    gate_sha_override: str | None = None,
    auto_push_remote: str | None = None,
    auto_push_branch: str | None = None,
    allow_dirty: bool = False,
    overwrite: bool = False,
) -> RunConfig:
    """Create and persist an immutable `run_config.json` inside `run_dir`."""
    run_real = run_dir.resolve()
    cfg_path = run_real / "run_config.json"
    if cfg_path.exists() and not overwrite:
        raise FileExistsError(f"run_config.json already exists: {cfg_path}")

    h_sha, h_dirty = git_repo_state(harness_repo)
    if h_dirty and not allow_dirty:
        raise RuntimeError(f"harness repo is dirty: {harness_repo} (pass --allow-dirty for dev)")
    effective_h_sha = f"{h_sha}-dirty" if h_dirty else h_sha

    if gate_repo is not None:
        g_sha, g_dirty = git_repo_state(gate_repo)
        if g_dirty:
            raise RuntimeError(f"harness-gate repo is dirty: {gate_repo}")
        effective_g_sha = g_sha
    elif gate_sha_override:
        effective_g_sha = gate_sha_override
    else:
        raise ValueError("either gate_repo or gate_sha_override must be provided")

    problems = build_problem_locks(run_real)
    stop = StopConditions.load(stop_conditions_path)
    cfg = RunConfig(
        run_id=run_id or run_real.name,
        harness_sha=effective_h_sha,
        gate_sha=effective_g_sha,
        problems=problems,
        stop_conditions=stop,
        auto_push_remote=auto_push_remote,
        auto_push_branch=auto_push_branch,
        created_at=datetime.now(UTC).isoformat(),
    )
    cfg.save(cfg_path)
    return cfg


def _run_gate_json(argv: list[str], timeout_s: float) -> tuple[bool, dict[str, Any] | None, str]:
    res = run_process(argv, timeout_s=timeout_s)
    if res.timed_out:
        return False, None, f"timed out after {timeout_s}s"
    try:
        payload = json.loads(res.stdout)
    except json.JSONDecodeError:
        return False, None, f"exit={res.returncode}, non-JSON output: {(res.stdout or res.stderr).strip()[:300]}"
    ok = res.returncode == 0 and isinstance(payload, dict) and payload.get("verdict") == "PASS"
    err = "" if ok else f"exit={res.returncode}, verdict={payload.get('verdict')}, errors={payload.get('errors')}"
    return ok, payload if isinstance(payload, dict) else None, err


def run_preflight(
    *,
    run_dir: Path,
    lean_proj: Path,
    pools_path: Path,
    gate_cmd: list[str],
    harness_repo: Path,
    gate_repo: Path | None = None,
    expected_lean: str | None = None,
    allow_dirty: bool = False,
    skip_canary: bool = False,
    timeout_s: float = 300.0,
) -> dict[str, Any]:
    """Run all pre-run invariant checks before starting an unattended `harness run`."""
    run_real = run_dir.resolve()
    lean_real = lean_proj.resolve()
    checks: dict[str, Any] = {}
    errors: list[str] = []

    cfg_path = run_real / "run_config.json"
    cfg: RunConfig | None = None
    try:
        cfg = RunConfig.load(cfg_path)
        checks["run_config_valid"] = True
    except (OSError, ValueError, KeyError, json.JSONDecodeError) as exc:
        checks["run_config_valid"] = False
        errors.append(f"run_config.json invalid: {exc}")

    if cfg is not None:
        lock_errs = verify_problem_locks(run_real, cfg.problems)
        checks["problems_intact"] = not lock_errs
        errors.extend(lock_errs)
    else:
        checks["problems_intact"] = False

    isolated = lean_real.is_dir() and not lean_real.is_relative_to(run_real)
    checks["lean_proj_isolated"] = isolated
    if not isolated:
        errors.append(f"lean_proj must exist outside run_dir: {lean_real}")

    h_sha, h_dirty = git_repo_state(harness_repo)
    h_actual = f"{h_sha}-dirty" if h_dirty else h_sha
    h_ok = (not h_dirty or allow_dirty) and (cfg is None or h_actual == cfg.harness_sha)
    checks["harness_clean"] = h_ok
    if not h_ok:
        errors.append(
            f"harness repo check failed: actual={h_actual!r}, expected={cfg.harness_sha if cfg else None!r}"
        )

    if gate_repo is not None:
        g_sha, g_dirty = git_repo_state(gate_repo)
        g_ok = (not g_dirty) and (cfg is None or g_sha == cfg.gate_sha)
        checks["gate_clean"] = g_ok
        if not g_ok:
            errors.append(
                f"gate repo check failed: sha={g_sha!r}, dirty={g_dirty}, expected={cfg.gate_sha if cfg else None!r}"
            )
    else:
        checks["gate_clean"] = None

    try:
        load_router(pools_path)
        checks["pools_valid"] = True
    except (OSError, ValueError, KeyError, json.JSONDecodeError) as exc:
        checks["pools_valid"] = False
        errors.append(f"pools config invalid: {exc}")

    pf_argv = [*gate_cmd, "preflight"]
    if expected_lean:
        pf_argv.extend(["--expected-lean", expected_lean])
    pf_ok, _, pf_err = _run_gate_json(pf_argv, timeout_s=timeout_s)
    checks["gate_preflight"] = pf_ok
    if not pf_ok:
        errors.append(f"gate preflight failed: {pf_err}")

    if skip_canary:
        checks["gate_canary"] = None
    else:
        can_ok, _, can_err = _run_gate_json([*gate_cmd, "canary"], timeout_s=timeout_s)
        checks["gate_canary"] = can_ok
        if not can_ok:
            errors.append(f"gate canary failed: {can_err}")

    return {
        "verdict": "PASS" if not errors else "FAIL",
        "run_id": cfg.run_id if cfg else run_real.name,
        "checks": checks,
        "errors": errors,
    }
