"""`harness init | preflight | run | replay | eval | promote | dryrun-check` entrypoint."""

from __future__ import annotations

import argparse
import json
import shlex
import subprocess
import sys
from pathlib import Path

from harness.core.config import RunConfig, StopConditions
from harness.core.proc import run_process
from harness.core.schemas import SchemaViolationError
from harness.dag.lean_check import FakeLeanChecker, LeanFileChecker
from harness.dag.workspace import LeanProjBusyError, lean_proj_run_lock
from harness.dryrun import check_acceptance, verify_result_shas
from harness.eval import evaluate_run, render_markdown
from harness.gate_client import GateClient
from harness.memory.events import EventStore, HashChainError
from harness.memory.ssd import SSDTamperError, ssd_state_hash
from harness.ops import init_run_config, run_preflight
from harness.pools.router import load_router
from harness.promote import PromotionConflict, promote_results
from harness.runner import Runner, RunnerConfig
from harness.workspace_git import RunCommitter, discover_git_root

REPO_ROOT = Path(__file__).resolve().parents[2]


def harness_sha() -> str:
    """Git sha of this repo, marked dirty if there are uncommitted changes (§7.1)."""
    def git(*args: str) -> str:
        return subprocess.run(["git", "-C", str(REPO_ROOT), *args], capture_output=True, text=True, check=False).stdout.strip()
    sha = git("rev-parse", "HEAD") or "unknown"
    return f"{sha}-dirty" if git("status", "--porcelain") else sha


def cmd_init(args: argparse.Namespace) -> int:
    cfg = init_run_config(
        run_dir=Path(args.run_dir),
        harness_repo=REPO_ROOT,
        stop_conditions_path=Path(args.stop_conditions),
        run_id=args.run_id,
        gate_repo=Path(args.gate_repo).resolve() if args.gate_repo else None,
        gate_sha_override=args.gate_sha,
        auto_push_remote=args.auto_push_remote,
        auto_push_branch=args.auto_push_branch,
        allow_dirty=args.allow_dirty,
        overwrite=args.overwrite,
    )
    print(json.dumps({"run_id": cfg.run_id, "config_sha": cfg.config_sha(), "problems": [p.pid for p in cfg.problems]}, indent=2))
    return 0


def cmd_preflight(args: argparse.Namespace) -> int:
    report = run_preflight(
        run_dir=Path(args.run_dir),
        lean_proj=Path(args.lean_proj),
        pools_path=Path(args.pools),
        gate_cmd=shlex.split(args.gate_cmd),
        harness_repo=REPO_ROOT,
        gate_repo=Path(args.gate_repo).resolve() if args.gate_repo else None,
        expected_lean=args.expected_lean,
        allow_dirty=args.allow_dirty,
        skip_canary=args.skip_canary,
    )
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if report["verdict"] == "PASS" else 1


def cmd_run(args: argparse.Namespace) -> int:
    run_dir = Path(args.run_dir).resolve()
    run_cfg_path = run_dir / "run_config.json"
    run_cfg = RunConfig.load(run_cfg_path) if run_cfg_path.is_file() else None

    stop = run_cfg.stop_conditions if run_cfg is not None else StopConditions.load(Path(args.stop_conditions))
    run_id = args.run_id or (run_cfg.run_id if run_cfg is not None else run_dir.name)
    gate_repo = Path(args.gate_repo).resolve() if args.gate_repo else None
    expected_gate_sha = args.gate_sha or (run_cfg.gate_sha if (run_cfg is not None and gate_repo is not None) else None)

    committer: RunCommitter | None = None
    if args.auto_commit is True or (args.auto_commit is None and discover_git_root(run_dir) not in (None, REPO_ROOT.resolve())):
        remote = run_cfg.auto_push_remote if run_cfg is not None else None
        branch = (run_cfg.auto_push_branch if run_cfg is not None else None) or "main"
        committer = RunCommitter(run_dir, remote=remote, branch=branch, harness_repo=REPO_ROOT)

    cfg = RunnerConfig(
        run_id=run_id,
        run_dir=run_dir,
        lean_proj=Path(args.lean_proj).resolve(),
        prompts_dir=Path(args.prompts_dir).resolve(),
        harness_sha=harness_sha(),
        stop=stop,
        max_cycles=args.max_cycles,
        call_timeout_s=args.call_timeout,
        pool_wait_max_s=args.pool_wait_max,
    )
    checker = FakeLeanChecker() if args.lean_check == "fake" else LeanFileChecker(cfg.lean_proj)
    gate = GateClient(shlex.split(args.gate_cmd), gate_repo=gate_repo, expected_sha=expected_gate_sha)
    runner = Runner(cfg, load_router(Path(args.pools)), gate, checker, committer=committer)
    try:
        with lean_proj_run_lock(cfg.lean_proj, holder=f"run_id={run_id}"):
            outcomes = runner.run()
    except LeanProjBusyError as exc:
        print(f"harness run refused: {exc}", file=sys.stderr)
        return 2
    print(json.dumps({pid: o.value for pid, o in outcomes.items()}, indent=2))
    return 0


def cmd_replay(args: argparse.Namespace) -> int:
    run_dir = Path(args.run_dir).resolve()
    try:
        records, state = EventStore(run_dir).replay(verify_disk_ssd=True)
    except (HashChainError, SSDTamperError, SchemaViolationError, ValueError, OSError) as exc:
        print(f"replay verification failed: {exc}", file=sys.stderr)
        return 1

    result_errors = verify_result_shas(run_dir, records)
    if result_errors:
        for err in result_errors:
            print(f"replay verification failed: {err}", file=sys.stderr)
        return 1

    rebuilt_hash = ssd_state_hash(state)
    last_event_hash = records[-1].event_hash if records else None
    matches: bool | None = None
    if args.expect_hash is not None:
        matches = rebuilt_hash == args.expect_hash
    else:
        fs_path = run_dir / "final_state.json"
        if fs_path.is_file():
            try:
                fs = json.loads(fs_path.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError) as exc:
                print(f"replay verification failed: invalid final_state.json: {exc}", file=sys.stderr)
                return 1
            matches = (
                fs.get("ssd_hash") == rebuilt_hash
                and fs.get("events") == len(records)
                and fs.get("last_event_hash") == last_event_hash
            )

    print(json.dumps({
        "events": len(records),
        "ssd_hash": rebuilt_hash,
        "outcomes": {pid: bp.outcome.value for pid, bp in state.blueprints.items()},
        "matches_final_state": matches,
    }, indent=2))
    return 1 if matches is False else 0


def cmd_eval(args: argparse.Namespace) -> int:
    run_dir = Path(args.run_dir).resolve()
    out_dir = Path(args.out).resolve() if args.out else run_dir / "eval"
    report = evaluate_run(run_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "report.json").write_text(
        json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    (out_dir / "report.md").write_text(render_markdown(report), encoding="utf-8")
    return 0


def cmd_promote(args: argparse.Namespace) -> int:
    lean_proj = Path(args.lean_proj)
    try:
        report = promote_results(Path(args.run_dir), lean_proj)
    except (PromotionConflict, HashChainError, SchemaViolationError, ValueError, OSError) as exc:
        print(f"promote failed: {exc}", file=sys.stderr)
        return 1

    print(json.dumps(report.to_dict(), indent=2, ensure_ascii=False))
    if args.gate_cmd:
        argv = [*shlex.split(args.gate_cmd), "lock", "--lean-proj", str(lean_proj)]
        res = run_process(argv, timeout_s=120.0)
        if res.returncode != 0:
            print(f"gate lock failed (exit={res.returncode}): {(res.stderr or res.stdout).strip()}", file=sys.stderr)
            return res.returncode if res.returncode is not None else 1
    return 0


def cmd_dryrun_check(args: argparse.Namespace) -> int:
    expected: dict[str, str] = {}
    for item in args.expect:
        if "=" not in item:
            print(f"invalid --expect value {item!r}, expected PID=OUTCOME", file=sys.stderr)
            return 2
        pid, outcome = item.split("=", 1)
        expected[pid.strip()] = outcome.strip()
    failures = check_acceptance(
        Path(args.run_dir),
        expected,
        allowed_violations=args.allowed_violations,
    )
    if not failures:
        print("PASS")
        return 0
    for f in failures:
        print(f)
    return 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="harness")
    sub = parser.add_subparsers(dest="cmd", required=True)

    init_p = sub.add_parser("init", help="freeze immutable run_config.json for a run")
    init_p.add_argument("--run-dir", required=True)
    init_p.add_argument("--stop-conditions", default=str(REPO_ROOT / "configs" / "stop_conditions.example.json"))
    init_p.add_argument("--run-id")
    init_p.add_argument("--gate-repo", help="path to harness-gate git repo")
    init_p.add_argument("--gate-sha", help="explicit gate_sha when not using --gate-repo")
    init_p.add_argument("--auto-push-remote")
    init_p.add_argument("--auto-push-branch")
    init_p.add_argument("--allow-dirty", action="store_true")
    init_p.add_argument("--overwrite", action="store_true")
    init_p.set_defaults(func=cmd_init)

    pf = sub.add_parser("preflight", help="verify run_config, locks, repos, pools, gate preflight & canary")
    pf.add_argument("--run-dir", required=True)
    pf.add_argument("--lean-proj", required=True)
    pf.add_argument("--pools", required=True)
    pf.add_argument("--gate-cmd", required=True)
    pf.add_argument("--gate-repo")
    pf.add_argument("--expected-lean")
    pf.add_argument("--allow-dirty", action="store_true")
    pf.add_argument("--skip-canary", action="store_true")
    pf.set_defaults(func=cmd_preflight)

    run = sub.add_parser("run", help="run (or resume) the cycle loop until every problem closes")
    run.add_argument("--run-dir", required=True, help="runs/<run_id>, must contain problems/<pid>/Target.lean")
    run.add_argument("--lean-proj", required=True, help="Lean project the Lean agent works in")
    run.add_argument("--pools", required=True, help="pools JSON (role → pool routing)")
    run.add_argument("--gate-cmd", required=True, help='e.g. "gate" or "python -m harness.testing.fake_gate"')
    run.add_argument("--gate-repo", help="path to harness-gate repo for pre/post SHA & clean checks")
    run.add_argument("--gate-sha", help="expected gate_sha (defaults to run_config.json if present)")
    run.add_argument("--prompts-dir", default=str(REPO_ROOT / "prompts"))
    run.add_argument("--run-id")
    run.add_argument("--stop-conditions", default=str(REPO_ROOT / "configs" / "stop_conditions.example.json"),
                     help="§8 stop conditions JSON (ignored when run_config.json is present)")
    run.add_argument("--max-cycles", type=int, default=10_000, help="safety net only")
    run.add_argument("--call-timeout", type=float, default=3600.0, help="seconds per agent call")
    run.add_argument("--pool-wait-max", type=float, default=21600.0,
                     help="seconds one call may wait for a rate-limited pool to come back (0 = fail at once)")
    run.add_argument("--lean-check", choices=["lean", "fake"], default="lean",
                     help="assembly checks with the real Lean toolchain (default) or a text stand-in")
    run.add_argument("--auto-commit", action=argparse.BooleanOptionalAction, default=None,
                     help="commit runs/<run_id> after each cycle (default: auto when inside a workspace git repo)")
    run.set_defaults(func=cmd_run)

    replay = sub.add_parser("replay", help="verify the hash chain and rebuild SSD from events")
    replay.add_argument("--run-dir", required=True)
    replay.add_argument("--expect-hash", help="optional expected ssd_hash to compare against")
    replay.set_defaults(func=cmd_replay)

    ev = sub.add_parser("eval", help="generate §7.4 evaluation report from logs/ only")
    ev.add_argument("--run-dir", required=True)
    ev.add_argument("--out", help="output directory (default: <run-dir>/eval)")
    ev.set_defaults(func=cmd_eval)

    prom = sub.add_parser("promote", help="promote gate-PASS proofs to lean_proj/Library/ (§5.7)")
    prom.add_argument("--run-dir", required=True)
    prom.add_argument("--lean-proj", required=True)
    prom.add_argument("--gate-cmd", help="if set, runs `<gate-cmd> lock --lean-proj <lean-proj>`")
    prom.set_defaults(func=cmd_promote)

    dc = sub.add_parser("dryrun-check", help="verify Phase 5 dry-run acceptance criteria")
    dc.add_argument("--run-dir", required=True)
    dc.add_argument("--expect", action="append", required=True, help="expected outcome as PID=OUTCOME")
    dc.add_argument("--allowed-violations", type=int, default=0)
    dc.set_defaults(func=cmd_dryrun_check)

    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
