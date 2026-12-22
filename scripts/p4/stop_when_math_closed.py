#!/usr/bin/env python3
"""Stop the P4 outer loop at a wave boundary once every mandatory math row is closed.

Math rows: mandatory rows in gates S, U, H, R, B, C, X, N, minus the freeze-time rows given with
--exclude (by default S.25, N.13, N.18, which are discipline/literature work done at freeze).
Closed: DISCHARGED, REFUTED or BLOCKED (BLOCKED = only an external action is left).

The stop happens only between a finished harvest and the end of the next wave's plan step, so
the ledger is saved and no harness run is active. The launcher is stopped first (it would
restart the driver), then every agent process the driver started, then the driver itself.
STATE.json then names the next step, so `scripts/p4/launch.sh` resumes from there (re-running
only the interrupted plan call).

With --stop-after wNN it also stops after that wave's harvest whatever the ledger says.

Run it detached:  nohup scripts/p4/stop_when_math_closed.py >> <tree>/stop_when.log 2>&1 &
"""
from __future__ import annotations

import argparse
import json
import os
import signal
import subprocess
import time
from datetime import datetime, timezone
from pathlib import Path

CLOSED = {"DISCHARGED", "REFUTED", "BLOCKED"}


def log(msg: str) -> None:
    print(f"{datetime.now(timezone.utc).isoformat(timespec='seconds')} {msg}", flush=True)


def pids(pattern: str) -> list[int]:
    res = subprocess.run(["pgrep", "-f", pattern], capture_output=True, text=True)
    return [int(p) for p in res.stdout.split() if int(p) != os.getpid()]


def children(pid: int) -> list[int]:
    res = subprocess.run(["pgrep", "-P", str(pid)], capture_output=True, text=True)
    out = []
    for c in (int(p) for p in res.stdout.split()):
        out.append(c)
        out.extend(children(c))
    return out


def open_math(ledger: Path, exclude: set[str]) -> list[str]:
    rows = json.loads(ledger.read_text(encoding="utf-8"))["rows"]
    return [f"{r['id']}={r['state']}" for r in rows
            if r["track"] == "mandatory" and r["gate"] in "SUHRBCXN"
            and r["id"] not in exclude and r["state"] not in CLOSED]


def at_boundary(state: dict) -> str | None:
    """The finished harvest's wave, if the driver is between it and the next plan's end."""
    w, done = state["wave"], set(state["done"])
    if f"w{w:02d}.harvest" in done:
        return f"w{w:02d}"
    if f"w{w - 1:02d}.harvest" in done and f"w{w:02d}.plan" not in done:
        return f"w{w - 1:02d}"
    return None


def stop_driver(tree: Path) -> None:
    for p in pids("scripts/p4/launch.sh"):
        log(f"SIGTERM launcher {p}")
        os.kill(p, signal.SIGTERM)
    drivers = pids("scripts/p4/driver.py --contract-sha")
    tree_pids = [c for d in drivers for c in children(d)]
    for p in tree_pids:  # agents run in their own sessions: signal each group
        try:
            os.killpg(p, signal.SIGTERM)
        except (ProcessLookupError, PermissionError):
            pass
    for p in drivers:
        try:
            os.kill(p, signal.SIGTERM)
        except ProcessLookupError:
            pass
    time.sleep(10)
    for p in tree_pids + drivers:
        try:
            os.kill(p, signal.SIGKILL)
            log(f"SIGKILL {p}")
        except ProcessLookupError:
            pass


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--tree", default=str(Path.home() / "dev" / "experiment-workspace" / "p4"))
    ap.add_argument("--exclude", default="S.25,N.13,N.18")
    ap.add_argument("--poll", type=float, default=20.0)
    ap.add_argument("--stop-after", default="", help="also stop once this wave's harvest is done, e.g. w20")
    a = ap.parse_args()
    tree, exclude = Path(a.tree), set(filter(None, a.exclude.split(",")))
    last = None
    while True:
        try:
            state = json.loads((tree / "STATE.json").read_text(encoding="utf-8"))
            remaining = open_math(tree / "ledger.json", exclude)
        except (OSError, ValueError) as exc:  # a write in progress: try again
            log(f"read failed: {exc}")
            time.sleep(a.poll)
            continue
        if not pids("scripts/p4/driver.py --contract-sha"):
            log("driver is not running; nothing to stop")
            return 1
        msg = f"wave {state['wave']}, open math rows: {', '.join(remaining) or 'none'}"
        if msg != last:
            log(msg)
            last = msg
        wave = at_boundary(state)
        deadline = bool(a.stop_after and wave and int(wave[1:]) >= int(a.stop_after.lstrip("w")))
        if (not remaining or deadline) and wave and not pids("bin/harness run"):
            why = "every mandatory math row is closed" if not remaining else f"--stop-after {a.stop_after} reached"
            log(f"{why} after {wave}.harvest; stopping the outer loop")
            stop_driver(tree)
            with (tree / "driver.log").open("a", encoding="utf-8") as f:
                f.write(f"{datetime.now(timezone.utc).isoformat(timespec='seconds')} STOPPED by "
                        f"stop_when_math_closed.py after {wave}.harvest ({why})\n")
            subprocess.run(["osascript", "-e", f'display notification "P4 stopped after {wave}: math closed" '
                            'with title "P4 driver"'], capture_output=True)
            return 0
        time.sleep(a.poll)


if __name__ == "__main__":
    raise SystemExit(main())
