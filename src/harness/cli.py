"""`harness run | replay` entrypoint."""

from __future__ import annotations

import argparse
import json
import shlex
import subprocess
import sys
from pathlib import Path

from harness.core.config import StopConditions
from harness.dag.lean_check import FakeLeanChecker, LeanFileChecker
from harness.gate_client import GateClient
from harness.memory.events import EventStore
from harness.memory.ssd import ssd_state_hash
from harness.pools.router import load_router
from harness.runner import Runner, RunnerConfig

REPO_ROOT = Path(__file__).resolve().parents[2]


def harness_sha() -> str:
    """Git sha of this repo, marked dirty if there are uncommitted changes (§7.1)."""
    def git(*args: str) -> str:
        return subprocess.run(["git", "-C", str(REPO_ROOT), *args], capture_output=True, text=True, check=False).stdout.strip()
    sha = git("rev-parse", "HEAD") or "unknown"
    return f"{sha}-dirty" if git("status", "--porcelain") else sha


def cmd_run(args: argparse.Namespace) -> int:
    run_dir = Path(args.run_dir).resolve()
    cfg = RunnerConfig(
        run_id=args.run_id or run_dir.name,
        run_dir=run_dir,
        lean_proj=Path(args.lean_proj).resolve(),
        prompts_dir=Path(args.prompts_dir).resolve(),
        harness_sha=harness_sha(),
        stop=StopConditions.load(Path(args.stop_conditions)),
        max_cycles=args.max_cycles,
        call_timeout_s=args.call_timeout,
    )
    checker = FakeLeanChecker() if args.lean_check == "fake" else LeanFileChecker(cfg.lean_proj)
    runner = Runner(cfg, load_router(Path(args.pools)), GateClient(shlex.split(args.gate_cmd)), checker)
    outcomes = runner.run()
    print(json.dumps({pid: o.value for pid, o in outcomes.items()}, indent=2))
    return 0


def cmd_replay(args: argparse.Namespace) -> int:
    records, state = EventStore(Path(args.run_dir)).replay(verify_disk_ssd=True)
    print(json.dumps({
        "events": len(records),
        "ssd_hash": ssd_state_hash(state),
        "outcomes": {pid: bp.outcome.value for pid, bp in state.blueprints.items()},
    }, indent=2))
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="harness")
    sub = parser.add_subparsers(dest="cmd", required=True)

    run = sub.add_parser("run", help="run (or resume) the cycle loop until every problem closes")
    run.add_argument("--run-dir", required=True, help="runs/<run_id>, must contain problems/<pid>/Target.lean")
    run.add_argument("--lean-proj", required=True, help="Lean project the Lean agent works in")
    run.add_argument("--pools", required=True, help="pools JSON (role → pool routing)")
    run.add_argument("--gate-cmd", required=True, help='e.g. "gate" or "python -m harness.testing.fake_gate"')
    run.add_argument("--prompts-dir", default=str(REPO_ROOT / "prompts"))
    run.add_argument("--run-id")
    run.add_argument("--stop-conditions", default=str(REPO_ROOT / "configs" / "stop_conditions.example.json"),
                     help="§8 stop conditions JSON (k, attempt caps, budgets, wall clock)")
    run.add_argument("--max-cycles", type=int, default=10_000, help="safety net only")
    run.add_argument("--call-timeout", type=float, default=3600.0, help="seconds per agent call")
    run.add_argument("--lean-check", choices=["lean", "fake"], default="lean",
                     help="assembly checks with the real Lean toolchain (default) or a text stand-in")
    run.set_defaults(func=cmd_run)

    replay = sub.add_parser("replay", help="verify the hash chain and rebuild SSD from events")
    replay.add_argument("--run-dir", required=True)
    replay.set_defaults(func=cmd_replay)

    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
