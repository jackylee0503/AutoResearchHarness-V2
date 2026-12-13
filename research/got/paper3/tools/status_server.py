#!/usr/bin/env python3
"""Paper 3 continuation status board. Serves http://127.0.0.1:8770 (local only).

Claim statuses come from board_ledger.json (re-read on every request); harness run states are read
live from runs/got-batch*/ and the process table on every request."""
import html
import json
import pathlib
import subprocess
import time
from datetime import datetime, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

RUNS = pathlib.Path.home() / "dev/experiment-workspace/runs"
HERE = pathlib.Path(__file__).parent
FIRST_BATCH = 26
DONE = ("PROVED_LEAN", "PASS", "DONE")
COLORS = {"PROVED_LEAN": "#1f7a3a", "PASS": "#1f7a3a", "DONE": "#1f7a3a", "SOLVED": "#1f7a3a",
          "PAPER_PROOF": "#9a6a00", "CONDITIONAL": "#9a6a00", "RUNNING": "#1d5fbf", "QUEUED": "#7a4fb0",
          "OPEN": "#666", "PARTIAL": "#9a6a00", "BLOCKED": "#a12", "REFUTED": "#a12", "FAILED": "#a12", "STOPPED": "#999"}
STAGES = [("B1", "Batch 1 (required)"), ("B2 req", "Batch 2 (required)"), ("B2 try", "Batch 2 (attempt)"),
          ("S2", "S2 literal bridge stages"), ("after", "After Batch 2"), ("final", "Final handoff")]


def badge(s):
    return (f"<span class=b style='background:{COLORS.get(s, '#666')}'>{html.escape(s)}</span>")


def live_dirs():
    try:
        out = subprocess.run(["ps", "-axo", "command"], capture_output=True, text=True).stdout
    except Exception:
        return set()
    live = set()
    for line in out.splitlines():
        if "run_unattended" in line or "harness run" in line:
            for tok in line.split():
                if "got-batch" in tok:
                    live.add(pathlib.Path(tok).name)
    return live


def age(ts):
    if not ts:
        return ""
    try:
        t = datetime.fromisoformat(ts.replace("Z", "+00:00"))
        if t.tzinfo is None:
            t = t.replace(tzinfo=timezone.utc)
        m = int((datetime.now(timezone.utc) - t).total_seconds() // 60)
        return f"{m} min ago" if m < 120 else f"{m // 60} h ago"
    except ValueError:
        return ts[:19]


def run_states():
    live = live_dirs()
    rows = []
    for d in sorted(RUNS.glob("got-batch*"), key=lambda p: int(p.name.removeprefix("got-batch") or 0)
                    if p.name.removeprefix("got-batch").isdigit() else 0):
        n = d.name.removeprefix("got-batch")
        if not n.isdigit() or int(n) < FIRST_BATCH or not (d / "problems").is_dir():
            continue
        final = d / "final_state.json"
        outcomes = json.loads(final.read_text()).get("outcomes", {}) if final.exists() else {}
        ev = d / "logs/events.jsonl"
        cycle, reason, last, lastev, gates = "-", {}, None, "", {}
        if ev.exists():
            for line in ev.read_text().splitlines():
                try:
                    e = json.loads(line)
                except json.JSONDecodeError:
                    continue
                cycle = e.get("cycle", cycle)
                last = e.get("ts", last)
                lastev = f"{e.get('event')} {e.get('node') or ''}".strip()
                if e.get("event") == "gate" and e.get("pid"):
                    gates[e["pid"]] = gates.get(e["pid"], 0) + 1
                if e.get("event") == "stop_check" and e.get("pid"):
                    reason[e["pid"]] = (e.get("detail") or {}).get("reason", "")
        for p in sorted(x.name for x in (d / "problems").iterdir() if x.is_dir()):
            if p in outcomes:
                st = outcomes[p]
            elif d.name in live:
                st = "RUNNING"
            else:
                st = "STOPPED"
            rows.append(dict(run=d.name, pid=p, st=st, cycle=cycle, reason=reason.get(p, ""),
                             last=last or "", lastev=lastev, gates=gates.get(p, 0)))
    return rows


def bar(done, total, width=180):
    w = int(width * done / total) if total else 0
    return (f"<span class=bar style='width:{width}px'><span style='width:{w}px'></span></span> "
            f"<b>{done}/{total}</b>")


def page():
    L = json.loads((HERE / "board_ledger.json").read_text())
    runs = run_states()
    running = [r for r in runs if r["st"] == "RUNNING"]
    solved = sorted([r for r in runs if r["st"] == "SOLVED"], key=lambda r: r["last"], reverse=True)
    other = [r for r in runs if r["st"] not in ("RUNNING", "SOLVED")]

    prog = ""
    for key, label in STAGES:
        rows = [r for r in L if r[1] == key]
        if not rows:
            continue
        ok = sum(r[3] in DONE for r in rows)
        chips = " ".join(f"<span title='{html.escape(r[2])}' class=chip style='border-color:{COLORS.get(r[3], '#666')};"
                         f"color:{COLORS.get(r[3], '#666')}'>{html.escape(r[0])}</span>" for r in rows)
        prog += f"<tr><td><b>{label}</b></td><td>{bar(ok, len(rows))}</td><td>{chips}</td></tr>"

    run_html = "".join(
        f"<tr><td>{r['run']}</td><td><b>{r['pid']}</b></td><td>cycle {r['cycle']}</td>"
        f"<td>{r['gates']} gate checks</td><td>{html.escape(r['lastev'])}</td><td>{age(r['last'])}</td></tr>"
        for r in running) or "<tr><td colspan=6>none</td></tr>"
    queued = [r for r in L if r[3] == "QUEUED"]
    q_html = "".join(f"<li><b>{html.escape(r[0])}</b>: {html.escape(r[2])} <i>({html.escape(r[4])})</i></li>"
                     for r in queued) or "<li>none</li>"
    sol_html = "".join(f"<tr><td>{r['run']}</td><td><b>{r['pid']}</b></td><td>{badge('SOLVED')}</td>"
                       f"<td>{age(r['last'])}</td></tr>" for r in solved[:12])
    oth_html = "".join(f"<tr><td>{r['run']}</td><td>{r['pid']}</td><td>{badge(r['st'])}</td>"
                       f"<td>{html.escape(str(r['reason']))}</td><td>{r['last'][:19]}</td></tr>" for r in other)

    led = ""
    for key, label in STAGES:
        rows = [r for r in L if r[1] == key]
        if not rows:
            continue
        led += f"<tr class=grp><td colspan=4>{label}</td></tr>" + "".join(
            f"<tr><td><b>{html.escape(i)}</b></td><td>{html.escape(c)}</td><td>{badge(s)}</td>"
            f"<td class=ev>{html.escape(e)}</td></tr>" for i, _, c, s, e in rows)

    tot = len(L)
    ok = sum(r[3] in DONE for r in L)
    return f"""<!DOCTYPE html><html><head><meta charset="utf-8"><meta http-equiv="refresh" content="30">
<title>Paper 3 continuation status</title>
<style>body{{font:14px -apple-system,sans-serif;margin:24px auto;max-width:1150px;color:#222}}
table{{border-collapse:collapse;width:100%;margin-bottom:22px}}td,th{{border-bottom:1px solid #e5e5e5;padding:5px 8px;text-align:left;vertical-align:top}}
th{{background:#f6f6f6}}.b{{color:#fff;padding:1px 7px;border-radius:3px;font-size:12px;white-space:nowrap}}
.bar{{display:inline-block;height:10px;background:#e8e8e8;border-radius:5px;vertical-align:middle}}.bar span{{display:block;height:10px;background:#1f7a3a;border-radius:5px}}
.chip{{display:inline-block;border:1px solid;border-radius:10px;padding:0 7px;margin:1px;font-size:12px}}
.grp td{{background:#fafafa;font-weight:600;padding-top:12px}}.ev{{color:#555;font-size:13px}}
h3{{margin:18px 0 6px}}details summary{{cursor:pointer;color:#555}}</style></head><body>
<h2>Paper 3 continuation: status</h2>
<p>Closed rows <b>{ok}/{tot}</b> · running <b>{len(running)}</b> · queued <b>{len(queued)}</b> ·
updated {time.strftime('%Y-%m-%d %H:%M:%S')} (auto-refresh 30 s)</p>
<h3>Progress</h3><table>{prog}</table>
<h3>Running now</h3><table><tr><th>run</th><th>problem</th><th>cycle</th><th>gate</th><th>last event</th><th>when</th></tr>{run_html}</table>
<h3>Queued</h3><ul>{q_html}</ul>
<h3>Recent results</h3><table><tr><th>run</th><th>problem</th><th>outcome</th><th>when</th></tr>{sol_html}</table>
<h3>Claim ledger</h3><table><tr><th>id</th><th>claim</th><th>status</th><th>evidence</th></tr>{led}</table>
<details><summary>Stopped / superseded runs ({len(other)})</summary><table>{oth_html}</table></details>
</body></html>"""


class H(BaseHTTPRequestHandler):
    def do_GET(self):
        try:
            body = page().encode()
            code = 200
        except Exception as e:  # keep the board up even if a log line is malformed
            body = f"board error: {html.escape(repr(e))}".encode()
            code = 500
        self.send_response(code)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *a):
        pass


if __name__ == "__main__":
    ThreadingHTTPServer(("127.0.0.1", 8770), H).serve_forever()
