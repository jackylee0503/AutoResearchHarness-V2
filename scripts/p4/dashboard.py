#!/usr/bin/env python3
"""Read-only local dashboard for an existing Paper 4 run."""

from __future__ import annotations

import argparse
import json
import re
import subprocess
from collections import Counter
from datetime import UTC, datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlsplit

PAGE = Path(__file__).with_name("dashboard.html")
WORKSPACE = Path.home() / "dev" / "experiment-workspace"
STAGES = ("plan", "audit", "run", "harvest")
FINAL_OUTCOMES = {"SOLVED", "PARTIAL", "EXHAUSTED", "CLOSED", "DISPROVED", "FAILED", "REFUTED"}


def read_json(path: Path):
    try:
        return json.loads(path.read_text())
    except (FileNotFoundError, json.JSONDecodeError):
        return {}


def tail(path: Path, limit: int = 96_000) -> list[str]:
    try:
        with path.open("rb") as file:
            length = file.seek(0, 2)
            file.seek(max(0, length - limit))
            content = file.read()
        if length > limit:
            content = content.partition(b"\n")[2]
        return content.decode("utf-8", errors="replace").splitlines()
    except FileNotFoundError:
        return []


def json_lines(path: Path) -> list[dict]:
    rows = []
    for line in tail(path):
        try:
            rows.append(json.loads(line))
        except json.JSONDecodeError:
            continue
    return rows


def driver_alive(tree: Path) -> bool | None:
    try:
        pid = int((tree / "driver.pid").read_text())
    except (FileNotFoundError, ValueError):
        return False
    try:
        result = subprocess.run(
            ["ps", "-ww", "-p", str(pid), "-o", "stat=,args="],
            capture_output=True, text=True, timeout=2, check=False,
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    if "not permitted" in result.stderr.lower():
        return None
    return result.returncode == 0 and not result.stdout.lstrip().startswith("Z") and (
        "scripts/p4/driver.py" in result.stdout and str(tree) in result.stdout
    )


def pending_calls(run: Path, since: str, cycle: int) -> list[dict]:
    directory = run / "archive" / "calls"
    started = datetime.fromisoformat(since).timestamp()
    pending = []
    for path in sorted(directory.glob("*.prompt.txt"))[-16:]:
        call_id = path.name.removesuffix(".prompt.txt")
        if path.stat().st_mtime < started or (directory / f"{call_id}.raw.txt").exists():
            continue
        prompt = path.read_text()
        fields = {}
        for key in ("pid", "node"):
            match = re.search(rf'^\s*"{key}": "([A-Za-z0-9_.*-]+)"', prompt, re.M)
            fields[key] = match[1] if match else None
        match = re.search(r'^\s*"cycle": ([0-9]+)', prompt, re.M)
        if match and int(match[1]) < cycle:
            continue
        pending.append({"id": call_id, "label": prompt.split("\n", 1)[0].lstrip("# "),
                        **fields})
    return pending


def snapshot(tree: Path, runs: Path) -> dict:
    state = read_json(tree / "STATE.json")
    ledger = read_json(tree / "ledger.json")
    wave = f"w{state.get('wave', 0):02d}"
    work = tree / "waves" / wave
    run = runs / f"p4-{wave}"
    plan = read_json(work / "plan.json")
    done = set(state.get("done", []))
    alive = driver_alive(tree)
    running = alive is not False and state.get("status") == "RUNNING"
    lines = tail(tree / "driver.log", 32_000)
    step_line = next((match for line in reversed(lines)
                      if (match := re.search(r"^(\S+) STEP (\S+) start$", line))), None)
    step = step_line[2] if step_line else None
    if not running or step in done:
        step = None
    busy = step == f"{wave}.run"

    finals = read_json(run / "final_state.json").get("outcomes", {})
    problems = []
    references: dict[str, list[str]] = {}
    for problem in plan.get("problems", []):
        pid = problem["pid"]
        blueprint = read_json(run / "ssd" / "blueprint" / f"{pid}.json")
        outcome = finals.get(pid, blueprint.get("outcome"))
        finished = pid in finals or outcome in FINAL_OUTCOMES
        problems.append({
            **problem, "outcome": outcome, "finished": finished,
            "nodes": dict(Counter(n["status"] for n in blueprint.get("nodes", {}).values())),
        })
        if not finished:
            for row in problem.get("row_ids", []):
                references.setdefault(row, []).append(pid)

    calls = json_lines(run / "logs" / "calls.jsonl")
    events = json_lines(run / "logs" / "events.jsonl")
    cycle = max((row.get("cycle", 0) for row in calls + events), default=0)
    pending = pending_calls(run, step_line[1], cycle) if busy else []
    active_items = {call["pid"] for call in pending}
    agents = json_lines(tree / "agents" / "calls.jsonl")
    tasks = []
    next_task = False
    for task in plan.get("tasks", []):
        tid = task["tid"]
        out = work / "tasks_out" / tid
        audits = {label: read_json(out / f"audit_{label}.json").get("verdict") for label in ("A", "B")}
        result = (out / "RESULT.md").is_file()
        finished = bool(audits["A"] and audits["B"])
        active = busy and not finished and not next_task
        if active:
            next_task = True
            active_items.add(tid)
        latest = next((call for call in reversed(agents) if call.get("tag", "").startswith(f"{wave}_{tid}_")), None)
        tasks.append({**task, "result": result, "audits": audits, "finished": finished,
                      "active": active, "last_call": latest})
        if not finished:
            for row in task.get("row_ids", []):
                references.setdefault(row, []).append(tid)

    def workflow_status(name):
        key = f"{wave}.{name}"
        if key in done:
            return "done"
        return "active" if key == step else "waiting"

    rows = [
        {key: row.get(key) for key in ("id", "gate", "track", "state", "statement", "depends_on", "next_attack")}
        for row in ledger.get("rows", [])
    ]
    for row in rows:
        row["scheduled_in"] = references.get(row["id"], [])
        row["active_in"] = [item for item in row["scheduled_in"] if item in active_items]

    timeline = [
        {"time": call.get("ended_at"), "label": call.get("role"), "item": call.get("pid"),
         "model": call.get("model"), "status": call.get("exit"), "cycle": call.get("cycle")}
        for call in calls[-20:]
    ] + [
        {"time": call.get("ts"), "label": call.get("tag"), "item": None,
         "model": call.get("requested_model"), "status": "ok" if call.get("ok") else "failed"}
        for call in agents[-20:] if call.get("tag", "").startswith(f"{wave}_")
    ]
    timeline.sort(key=lambda call: call["time"] or "", reverse=True)
    return {
        "updated": datetime.now(UTC).isoformat(), "wave": wave,
        "status": state.get("status", "UNKNOWN"), "alive": alive, "active_step": step,
        "stages": [{"id": name, "status": workflow_status(name)} for name in STAGES],
        "problems": problems, "tasks": tasks, "history": state.get("history", []),
        "rows": rows, "last_cycle": cycle, "pending_calls": pending,
        "activity": timeline[:12], "last_event": events[-1] if events else None,
        "last_crash": state.get("last_crash"), "logs": lines[-8:],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tree", type=Path, default=WORKSPACE / "p4")
    parser.add_argument("--runs", type=Path, default=WORKSPACE / "runs")
    parser.add_argument("--port", type=int, default=8764)
    args = parser.parse_args()
    tree, runs = args.tree.resolve(), args.runs.resolve()

    class Handler(BaseHTTPRequestHandler):
        def do_GET(self):
            path = urlsplit(self.path).path
            if path == "/":
                self.send_bytes(PAGE.read_bytes(), "text/html; charset=utf-8")
            elif path == "/api/status":
                body = json.dumps(snapshot(tree, runs), ensure_ascii=False).encode()
                self.send_bytes(body, "application/json; charset=utf-8")
            else:
                self.send_error(404)

        def send_bytes(self, body, content_type):
            self.send_response(200)
            self.send_header("Content-Type", content_type)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def log_message(self, _format, *_args):
            pass

    with ThreadingHTTPServer(("127.0.0.1", args.port), Handler) as server:
        print(f"Paper 4 dashboard: http://127.0.0.1:{server.server_port}", flush=True)
        server.serve_forever()


if __name__ == "__main__":
    main()
