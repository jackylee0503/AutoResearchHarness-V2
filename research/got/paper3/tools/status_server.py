#!/usr/bin/env python3
"""Paper 3 continuation status board. Serves http://127.0.0.1:8770 (local only).

Claim statuses come from the static LEDGER table below (edit as results land);
harness run states are read live from runs/got-batch*/ on every request."""
import html
import json
import pathlib
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

RUNS = pathlib.Path.home() / "dev/experiment-workspace/runs"
FIRST_BATCH = 26

# (id, target, claim, status, evidence)
LEDGER = [
    ("E1", "B1", "ε=b/2, w=1 ⇒ p=½ on every jointly supported history; S_k=0", "PROVED_LEAN", "EQ1 · Paper3.EqualityBoundary.equality_w_one"),
    ("E1+", "B1", "ε=b/2: E Σ(p−½)² ≤ (1+b⁻⁴)ln(1/w)", "PROVED_LEAN", "EQ1 (ii)"),
    ("TILT", "B1", "∀ε: E Σ_NT [b(½+|p−½|)−ε]₊² ≤ (b²+b⁻²)ln(1/w)", "PROVED_LEAN", "EQ1 (i)"),
    ("E2", "B1", "ε=b/2, 0<w<1: non-ties at infinitely many depths, S_{e_j+1}=j+1", "PROVED_LEAN", "EQ2 · Paper3.ForcedEndpoint.forced_endpoint"),
    ("ENERGY", "B1", "f ≤ bd+D ⇒ E Σf² ≤ 2B(b²+b⁻²)", "PROVED_LEAN", "Paper3.EnergyBound.energy_bound"),
    ("F", "B1", "fair response: E Σ[bz−ε]₊² ≤ (b²+b⁻²)ln(1/w)", "PROVED_LEAN", "Paper3.FairResponse.fair_response"),
    ("G1-bin", "B1", "two Bayesian players, MP: E Σ[bg−ε₁−ε₂]₊² ≤ 2(b²+b⁻²)ln(1/w₁w₂)", "PROVED_LEAN", "Paper3.MutualTwo.mutual_two"),
    ("G3", "B1", "lower family b²·min(k,N), w=4⁻ᴺ, global exact optimality", "PROVED_LEAN", "Paper3.MutualLower.mutual_lower"),
    ("KLMERGEN", "B1", "finite Pinsker + merging, n columns", "PROVED_LEAN", "GrainOfTruth.Games.MergeN.kl_merge_n"),
    ("R1", "B1", "clean-clone build of VerifyPaper3", "PASS", "5e743d4 (009eff1 failed: untracked file)"),
    ("R2", "B1", "independent statement audit, 11 baseline headlines", "DONE", "R2_STATEMENT_AUDIT.md: all MATCH, 15 prose over-claims"),
    ("R3", "B1", "two-component binding NV for Thm 3.2/3.3", "PROVED_LEAN", "ForcedMixingNV.two_component_nonvacuity"),
    ("R4", "B1", "Corollary 3.4 in Lean", "PROVED_LEAN", "NoFiniteGrid.no_finite_grid"),
    ("G1-fin", "B2 req", "finite constant-sum games", "PROVED_LEAN", "Paper3.MutualFinite.mutual_finite (batch34); merge into main pending"),
    ("T", "B2 req", "moving target at same-O sampler level", "PAPER_PROOF", "S1_T_PAPER.md; Lean CONDITIONAL: TSAMP + TSAMPNV"),
    ("S1", "B2 req", "semantic joint existence (ReflectiveBridge)", "PAPER_PROOF", "S1_T_PAPER.md; Lean KFG ⇒ bridge: S1KFG"),
    ("AUDIT2", "B2 req", "clean replay + independent audit of the new headlines", "OPEN", "Batch 1 part done: AUDIT2_BATCH1.md, no MAJOR; gaps F count, G1 a.s./counts → FGCOR; wave-1 headlines pending"),
    ("G2", "B2 try", "E ΣD² ≤ ln(1/w)/(2b); F with b⁻³", "OPEN", "GTWO"),
    ("E+", "B2 try", "Ω(k/log k) non-ties at ε=b/2", "OPEN", "EPLUS"),
    ("PATH", "B2 try", "Cor 4.2 a.s., F a.s., E1+ a.s. (Ionescu-Tulcea)", "OPEN", "PATHAS"),
    ("NVA3", "B2 try", "Thm 4.1 NV with w<1, positive count, binding", "OPEN", "NVA3"),
    ("S2", "after", "literal oracle bridge", "OPEN", "S2_PLAN.md stages A–H; S2A running (batch35)"),
    ("B", "after", "oracle mismatch branch (B0 freeze → B1)", "OPEN", "B0 frozen v1.0; B-a distinct oracles (sketch); B-b cross-dominance ⇒ gap→0; obstruction: local-modification lemma"),
    ("HANDOFF", "final", "ledger, declarations, logs, assumptions diagram, §§1,4–9 corrections", "OPEN", "—"),
]

COLORS = {"PROVED_LEAN": "#1f7a3a", "PASS": "#1f7a3a", "DONE": "#1f7a3a", "PAPER_PROOF": "#9a6a00",
          "CONDITIONAL": "#9a6a00", "OPEN": "#555", "BLOCKED": "#a12", "REFUTED": "#a12"}


def run_states():
    rows = []
    for d in sorted(RUNS.glob("got-batch*")):
        try:
            n = int(d.name.removeprefix("got-batch"))
        except ValueError:
            continue
        if n < FIRST_BATCH or not (d / "problems").is_dir():
            continue
        final = d / "final_state.json"
        outcomes = {}
        if final.exists():
            outcomes = json.loads(final.read_text()).get("outcomes", {})
        ev = d / "logs/events.jsonl"
        cycle, reason, last = "-", {}, None
        if ev.exists():
            for line in ev.read_text().splitlines():
                try:
                    e = json.loads(line)
                except json.JSONDecodeError:
                    continue
                cycle = e.get("cycle", cycle)
                last = e.get("ts", last)
                if e.get("event") == "stop_check" and e.get("pid"):
                    reason[e["pid"]] = (e.get("detail") or {}).get("reason", "")
        for p in sorted(x.name for x in (d / "problems").iterdir() if x.is_dir()):
            st = outcomes.get(p, "RUNNING" if not final.exists() else "?")
            rows.append((d.name, p, st, cycle, reason.get(p, ""), last or ""))
    return rows


def page():
    LEDGER = json.loads((pathlib.Path(__file__).parent / 'board_ledger.json').read_text())
    ok = sum(1 for r in LEDGER if r[3] in ("PROVED_LEAN", "PASS", "DONE"))
    req = [r for r in LEDGER if r[1] == "B2 req"]
    req_ok = sum(1 for r in req if r[3] in ("PROVED_LEAN", "DONE"))
    lr = "".join(
        f"<tr><td>{html.escape(i)}</td><td>{html.escape(t)}</td><td>{html.escape(c)}</td>"
        f"<td><span style='color:#fff;background:{COLORS.get(s, '#555')};padding:1px 6px;border-radius:3px'>{s}</span></td>"
        f"<td>{html.escape(e)}</td></tr>" for i, t, c, s, e in LEDGER)
    rr = "".join(
        f"<tr><td>{a}</td><td>{p}</td><td><b>{s}</b></td><td>{c}</td><td>{html.escape(str(r))}</td><td>{l[:19]}</td></tr>"
        for a, p, s, c, r, l in run_states())
    return f"""<!DOCTYPE html><html><head><meta charset="utf-8"><meta http-equiv="refresh" content="30">
<title>Paper 3 continuation status</title>
<style>body{{font:14px -apple-system,sans-serif;margin:24px;max-width:1200px}}table{{border-collapse:collapse;width:100%;margin-bottom:24px}}
td,th{{border-bottom:1px solid #ddd;padding:5px 8px;text-align:left;vertical-align:top}}th{{background:#f4f4f4}}</style></head><body>
<h2>Paper 3 continuation: status</h2>
<p>Batch 1 exit: <b>met</b>. Batch 2 required: <b>{req_ok}/{len(req)}</b>. Ledger rows closed: <b>{ok}/{len(LEDGER)}</b>.
After Batch 2: S2, B, final handoff. Refreshes every 30 s. Updated {time.strftime('%Y-%m-%d %H:%M:%S')}.</p>
<h3>Harness runs (live)</h3><table><tr><th>run</th><th>problem</th><th>outcome</th><th>cycle</th><th>stop reason</th><th>last event (UTC)</th></tr>{rr}</table>
<h3>Claim ledger</h3><table><tr><th>id</th><th>stage</th><th>claim</th><th>status</th><th>evidence</th></tr>{lr}</table>
</body></html>"""


class H(BaseHTTPRequestHandler):
    def do_GET(self):
        body = page().encode()
        self.send_response(200)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *a):
        pass


if __name__ == "__main__":
    ThreadingHTTPServer(("127.0.0.1", 8770), H).serve_forever()
