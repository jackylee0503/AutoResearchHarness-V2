#!/usr/bin/env python3
"""Read-only live web dashboard for AutoResearchHarness-V2 runs (real SVG DAG + live activity)."""

from __future__ import annotations

import argparse
import json
import subprocess
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any
from urllib.parse import parse_qs, urlparse


def _read_jsonl(path: Path) -> list[dict[str, Any]]:
    if not path.is_file():
        return []
    out: list[dict[str, Any]] = []
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            out.append(json.loads(line))
        except json.JSONDecodeError:
            pass
    return out


def _read_json(path: Path) -> Any:
    if not path.is_file():
        return None
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None


def _detect_running(run_dir: Path) -> list[dict[str, str]]:
    res = subprocess.run(
        ["ps", "-axo", "pid,etime,stat,command"],
        capture_output=True,
        text=True,
        check=False,
    )
    needle = str(run_dir)
    procs: list[dict[str, str]] = []
    for line in res.stdout.splitlines()[1:]:
        if needle in line and "watch_lab.py" not in line:
            parts = line.strip().split(None, 3)
            if len(parts) == 4:
                procs.append({"pid": parts[0], "etime": parts[1], "stat": parts[2], "cmd": parts[3]})
    return procs


def _snapshot(run_dir: Path) -> dict[str, Any]:
    calls = _read_jsonl(run_dir / "logs" / "calls.jsonl")
    events = _read_jsonl(run_dir / "logs" / "events.jsonl")
    violations = _read_jsonl(run_dir / "logs" / "violations.jsonl")

    dram = _read_json(run_dir / "dram" / "current_task.json")
    active_calls = _read_json(run_dir / "dram" / "active_calls.json")
    if not isinstance(active_calls, list):
        active_calls = []
    procs = _detect_running(run_dir)
    if not procs:
        # Process is not running, so any leftover active_calls file is stale
        active_calls = []

    blueprints: dict[str, Any] = {}
    ssd_dir = run_dir / "ssd" / "blueprint"
    if ssd_dir.is_dir():
        for fp in sorted(ssd_dir.glob("*.json")):
            data = _read_json(fp)
            if isinstance(data, dict):
                blueprints[fp.stem] = data

    # Also expose cache verdicts per node so DAG nodes can show PASS/GAP badges
    cache_verdicts: dict[str, dict[str, Any]] = {}
    cache_dir = run_dir / "cache"
    if cache_dir.is_dir():
        for pdir in sorted(p for p in cache_dir.iterdir() if p.is_dir()):
            for fp in pdir.glob("*.json"):
                entry = _read_json(fp)
                if isinstance(entry, dict) and entry.get("node"):
                    cache_verdicts[entry["node"]] = {
                        "verdict": entry.get("verdict"),
                        "gaps_count": len(entry.get("gaps") or []),
                        "outline_count": len(entry.get("outline") or []),
                    }

    lab_log_path = run_dir / "lab.log"
    lab_log_tail = ""
    if lab_log_path.is_file():
        lines = lab_log_path.read_text(encoding="utf-8", errors="replace").splitlines()
        lab_log_tail = "\n".join(lines[-35:])

    total_tokens = {"input": 0, "cached": 0, "output": 0, "reasoning": 0}
    for c in calls:
        t = c.get("tokens") or {}
        total_tokens["input"] += int(t.get("input") or 0)
        total_tokens["cached"] += int(t.get("cached_input") or 0)
        total_tokens["output"] += int(t.get("output") or 0)
        total_tokens["reasoning"] += int(t.get("reasoning") or 0)

    return {
        "run_dir": str(run_dir),
        "run_id": run_dir.name,
        "procs": procs,
        "dram": dram,
        "active_calls": active_calls,
        "blueprints": blueprints,
        "cache_verdicts": cache_verdicts,
        "calls_total": len(calls),
        "calls_recent": list(reversed(calls[-30:])),
        "events_total": len(events),
        "events_recent": list(reversed(events[-25:])),
        "violations_total": len(violations),
        "violations_recent": list(reversed(violations[-15:])),
        "total_tokens": total_tokens,
        "lab_log_tail": lab_log_tail,
    }


HTML_PAGE = r"""<!doctype html>
<html lang="ko">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width,initial-scale=1" />
<title>AutoResearch Lab Monitor</title>
<style>
  :root {
    --bg: #0b0f17; --card: #131a26; --border: #233044; --text: #e6edf7; --muted: #8fa1ba;
    --green: #22c55e; --red: #ef4444; --amber: #f59e0b; --blue: #38bdf8; --purple: #a78bfa; --cyan: #06b6d4;
  }
  * { box-sizing: border-box; }
  body { margin: 0; font-family: -apple-system, BlinkMacSystemFont, "SF Pro Text", "Segoe UI", sans-serif;
         background: var(--bg); color: var(--text); padding: 20px; }
  header { display: flex; justify-content: space-between; align-items: center; margin-bottom: 14px;
           padding-bottom: 12px; border-bottom: 1px solid var(--border); flex-wrap: wrap; gap: 10px; }
  h1 { margin: 0; font-size: 20px; font-weight: 700; display: flex; align-items: center; gap: 10px; }
  .pill { font-size: 11.5px; font-weight: 600; padding: 2px 9px; border-radius: 999px; display: inline-flex; align-items: center; gap: 5px; }
  .pill.run { background: rgba(34,197,94,.16); color: var(--green); border: 1px solid rgba(34,197,94,.4); }
  .pill.stop { background: rgba(239,68,68,.16); color: var(--red); border: 1px solid rgba(239,68,68,.4); }
  .pill.warn { background: rgba(245,158,11,.16); color: var(--amber); border: 1px solid rgba(245,158,11,.4); }
  .pill.info { background: rgba(56,189,248,.16); color: var(--blue); border: 1px solid rgba(56,189,248,.4); }
  .pill.split { background: rgba(167,139,250,.16); color: var(--purple); border: 1px solid rgba(167,139,250,.4); }
  .grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(210px, 1fr)); gap: 12px; margin-bottom: 14px; }
  .card { background: var(--card); border: 1px solid var(--border); border-radius: 12px; padding: 14px 16px; margin-bottom: 14px; }
  .card h2 { margin: 0 0 10px 0; font-size: 12.5px; text-transform: uppercase; letter-spacing: .06em; color: var(--muted);
             display: flex; justify-content: space-between; align-items: center; gap: 8px; }
  .stat { font-size: 24px; font-weight: 700; }
  .sub { font-size: 12px; color: var(--muted); margin-top: 4px; }
  .cols { display: grid; grid-template-columns: 1.2fr 1fr; gap: 16px; }
  @media (max-width: 1000px) { .cols { grid-template-columns: 1fr; } }
  table { width: 100%; border-collapse: collapse; font-size: 12.5px; }
  th, td { text-align: left; padding: 7px 8px; border-bottom: 1px solid var(--border); }
  th { color: var(--muted); font-weight: 600; }
  tr:hover { background: rgba(255,255,255,.03); }
  .mono { font-family: ui-monospace, SFMono-Regular, Menlo, monospace; }
  pre { background: #090d14; border: 1px solid var(--border); border-radius: 8px; padding: 12px;
        overflow-x: auto; font-size: 12px; line-height: 1.45; margin: 0; max-height: 300px; white-space: pre-wrap; }
  a.btn, button.btn { color: var(--blue); text-decoration: none; cursor: pointer; background: rgba(56,189,248,.1);
                      border: 1px solid rgba(56,189,248,.3); border-radius: 6px; padding: 3px 9px; font-size: 12px; }
  a.btn:hover, button.btn:hover { background: rgba(56,189,248,.22); }
  /* Live activity banner */
  .live-banner { background: linear-gradient(90deg, rgba(6,182,212,.14), rgba(56,189,248,.06));
                 border: 1px solid rgba(6,182,212,.45); border-radius: 12px; padding: 12px 16px;
                 margin-bottom: 14px; display: flex; flex-wrap: wrap; align-items: center; gap: 12px; }
  .live-banner.idle { background: var(--card); border-color: var(--border); }
  .live-dot { width: 9px; height: 9px; border-radius: 50%; background: var(--cyan);
              box-shadow: 0 0 0 0 rgba(6,182,212,.75); animation: pulse 1.6s infinite; flex-shrink: 0; }
  .live-dot.idle { background: var(--muted); animation: none; box-shadow: none; }
  @keyframes pulse {
    0% { box-shadow: 0 0 0 0 rgba(6,182,212,.75); }
    70% { box-shadow: 0 0 0 9px rgba(6,182,212,0); }
    100% { box-shadow: 0 0 0 0 rgba(6,182,212,0); }
  }
  .live-chip { background: #0d1624; border: 1px solid rgba(56,189,248,.35); border-radius: 8px;
               padding: 6px 10px; font-size: 12.5px; display: inline-flex; align-items: center; gap: 8px; }
  /* DAG container */
  .dag-toolbar { display: flex; align-items: center; gap: 8px; flex-wrap: wrap; }
  .dag-legend { display: flex; gap: 10px; flex-wrap: wrap; font-size: 11.5px; color: var(--muted); margin-bottom: 10px; }
  .dag-legend span { display: inline-flex; align-items: center; gap: 5px; }
  .dot-swatch { width: 10px; height: 10px; border-radius: 3px; display: inline-block; }
  .dag-wrap { background: #090d14; border: 1px solid var(--border); border-radius: 10px;
              overflow: auto; padding: 12px; margin-bottom: 14px; cursor: grab; user-select: none; }
  .dag-wrap.dragging { cursor: grabbing; }
  .dag-node { cursor: pointer; }
  .dag-node rect.box { transition: filter .15s, stroke-width .15s; }
  .dag-node:hover rect.box { filter: brightness(1.18); stroke-width: 2.4; }
  @keyframes activeStroke {
    0%, 100% { stroke-opacity: 1; }
    50% { stroke-opacity: .35; }
  }
  .dag-node.active rect.halo { animation: activeStroke 1.4s ease-in-out infinite; }
  #modal { display: none; position: fixed; inset: 0; background: rgba(0,0,0,.72); z-index: 99; padding: 30px; }
  #modal-inner { background: var(--card); border: 1px solid var(--border); border-radius: 12px;
                 max-width: 920px; margin: 0 auto; padding: 18px; max-height: 88vh; overflow: auto; }
</style>
</head>
<body>
<header>
  <h1>
    <span>AutoResearch Lab Monitor</span>
    <span id="run-id" class="pill info">...</span>
    <span id="status-pill" class="pill stop">CHECKING</span>
  </h1>
  <div class="sub mono" id="updated">갱신 중...</div>
</header>

<div id="live-banner" class="live-banner idle">
  <span id="live-dot" class="live-dot idle"></span>
  <div id="live-content" class="sub">현재 진행 중인 작업 확인 중...</div>
</div>

<div class="grid">
  <div class="card"><h2>총 호출 (Calls)</h2><div class="stat" id="calls-total">0</div><div class="sub" id="proc-info">-</div></div>
  <div class="card"><h2>이벤트 (Events)</h2><div class="stat" id="events-total">0</div><div class="sub" id="dram-info">DRAM: idle</div></div>
  <div class="card"><h2>위반 (Violations)</h2><div class="stat" id="viol-total">0</div><div class="sub">schema / lock / lint</div></div>
  <div class="card"><h2>토큰 합계</h2><div class="stat" id="tok-total">0</div><div class="sub" id="tok-sub">-</div></div>
</div>

<div class="card">
  <h2>
    <span>문제별 DAG 현황 (Blueprints — 노드 클릭 시 상세 보기)</span>
    <span class="dag-toolbar">
      <button class="btn" onclick="setZoom(zoom - 0.15)">−</button>
      <span class="mono sub" id="zoom-label" style="margin:0;">100%</span>
      <button class="btn" onclick="setZoom(zoom + 0.15)">+</button>
      <button class="btn" onclick="setZoom(1.0)">Reset</button>
    </span>
  </h2>
  <div class="dag-legend">
    <span><i class="dot-swatch" style="background:#22c55e;"></i>PROVED</span>
    <span><i class="dot-swatch" style="background:#a78bfa;"></i>SPLIT</span>
    <span><i class="dot-swatch" style="background:#38bdf8;"></i>OPEN</span>
    <span><i class="dot-swatch" style="background:#f59e0b;"></i>LEAF_READY</span>
    <span><i class="dot-swatch" style="background:#ef4444;"></i>DEAD / BLOCKED</span>
    <span><i class="dot-swatch" style="background:#06b6d4; box-shadow:0 0 6px #06b6d4;"></i>현재 작업 중</span>
  </div>
  <div id="blueprints">불러오는 중...</div>
</div>

<div class="cols">
  <div class="card">
    <h2>최근 모델 호출 (calls.jsonl — 클릭하면 출력 보기)</h2>
    <table>
      <thead><tr><th>C</th><th>ID</th><th>Role</th><th>Pool / Model</th><th>Exit</th><th>Dur</th><th>Out</th></tr></thead>
      <tbody id="calls-body"></tbody>
    </table>
  </div>
  <div>
    <div class="card">
      <h2>lab.log (최근 출력)</h2>
      <pre class="mono" id="lab-log"></pre>
    </div>
    <div class="card">
      <h2>최근 이벤트 (events.jsonl)</h2>
      <table>
        <thead><tr><th>C</th><th>PID</th><th>Node</th><th>Event</th></tr></thead>
        <tbody id="events-body"></tbody>
      </table>
    </div>
  </div>
</div>

<div id="modal" onclick="if(event.target.id==='modal') this.style.display='none'">
  <div id="modal-inner">
    <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:10px;">
      <strong class="mono" id="modal-title"></strong>
      <a class="btn" onclick="document.getElementById('modal').style.display='none'">닫기 ✕</a>
    </div>
    <pre class="mono" id="modal-body" style="max-height:72vh;"></pre>
  </div>
</div>

<script>
let zoom = 1.0;
let lastState = null;
const dagScrollPos = {};
let activeDrag = null;
let suppressNodeClickUntil = 0;
let pendingRender = false;

function onNodeClick(pid, id) {
  if (Date.now() < suppressNodeClickUntil) return;
  viewNode(pid, id);
}

function attachDagDrag() {
  document.querySelectorAll('.dag-wrap').forEach(el => {
    const key = el.dataset.dagKey;
    if (key && dagScrollPos[key]) {
      el.scrollLeft = dagScrollPos[key].left;
      el.scrollTop = dagScrollPos[key].top;
    }
    el.addEventListener('scroll', () => {
      if (key) dagScrollPos[key] = { left: el.scrollLeft, top: el.scrollTop };
    }, { passive: true });
    el.addEventListener('mousedown', e => {
      if (e.button !== 0) return;
      activeDrag = {
        el,
        key,
        startX: e.clientX,
        startY: e.clientY,
        scrollLeft: el.scrollLeft,
        scrollTop: el.scrollTop,
        moved: false,
      };
      el.classList.add('dragging');
      e.preventDefault();
    });
    el.addEventListener('wheel', e => {
      if (e.ctrlKey || e.metaKey) {
        e.preventDefault();
        setZoom(zoom + (e.deltaY < 0 ? 0.1 : -0.1));
      }
    }, { passive: false });
  });
}

window.addEventListener('mousemove', e => {
  if (!activeDrag) return;
  const dx = e.clientX - activeDrag.startX;
  const dy = e.clientY - activeDrag.startY;
  if (Math.abs(dx) > 4 || Math.abs(dy) > 4) activeDrag.moved = true;
  activeDrag.el.scrollLeft = activeDrag.scrollLeft - dx;
  activeDrag.el.scrollTop = activeDrag.scrollTop - dy;
  if (activeDrag.key) {
    dagScrollPos[activeDrag.key] = {
      left: activeDrag.el.scrollLeft,
      top: activeDrag.el.scrollTop,
    };
  }
});

window.addEventListener('mouseup', () => {
  if (!activeDrag) return;
  activeDrag.el.classList.remove('dragging');
  if (activeDrag.moved) suppressNodeClickUntil = Date.now() + 180;
  activeDrag = null;
  if (pendingRender && lastState) {
    pendingRender = false;
    renderBlueprints(lastState);
  }
});

function setZoom(z) {
  zoom = Math.max(0.45, Math.min(1.6, Math.round(z * 100) / 100));
  document.getElementById('zoom-label').textContent = Math.round(zoom * 100) + '%';
  if (lastState) renderBlueprints(lastState);
}
function fmtNum(n) { return (n || 0).toLocaleString(); }
function esc(s) {
  return String(s || '').replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;');
}
function fmtElapsed(iso) {
  if (!iso) return '';
  const sec = Math.max(0, Math.floor((Date.now() - Date.parse(iso)) / 1000));
  const m = Math.floor(sec / 60), s = sec % 60;
  return m > 0 ? `${m}m ${String(s).padStart(2,'0')}s` : `${s}s`;
}
function badge(exit) {
  if (exit === 'ok') return '<span class="pill run">ok</span>';
  if (exit === 'rate_limited') return '<span class="pill warn">rate_limited</span>';
  return '<span class="pill stop">' + esc(exit) + '</span>';
}
function statusPill(st) {
  if (st === 'PROVED' || st === 'SOLVED') return '<span class="pill run">' + esc(st) + '</span>';
  if (st === 'SPLIT') return '<span class="pill split">SPLIT</span>';
  if (st === 'LEAF_READY') return '<span class="pill warn">LEAF_READY</span>';
  if (st === 'DEAD' || st === 'FAILED' || st === 'BLOCKED') return '<span class="pill stop">' + esc(st) + '</span>';
  return '<span class="pill info">' + esc(st) + '</span>';
}
function statusColor(st) {
  if (st === 'PROVED' || st === 'SOLVED') return { fill: '#0d2618', stroke: '#22c55e', text: '#4ade80' };
  if (st === 'SPLIT') return { fill: '#1c1530', stroke: '#a78bfa', text: '#c4b5fd' };
  if (st === 'LEAF_READY') return { fill: '#2a1d0b', stroke: '#f59e0b', text: '#fbbf24' };
  if (st === 'DEAD' || st === 'FAILED' || st === 'BLOCKED') return { fill: '#2a1114', stroke: '#ef4444', text: '#f87171' };
  return { fill: '#0e1e2e', stroke: '#38bdf8', text: '#7dd3fc' };
}
function shortLemmaName(node) {
  const stmt = node.lean_stmt || '';
  const m = stmt.match(/\b(?:lemma|theorem)\s+([A-Za-z0-9_'.]+)/);
  if (m) return m[1];
  const inf = (node.informal || '').split('\n')[0].trim();
  return inf || node.id;
}

async function viewNode(pid, id) {
  const res = await fetch('/api/node?pid=' + encodeURIComponent(pid) + '&id=' + encodeURIComponent(id));
  const d = await res.json();
  document.getElementById('modal-title').textContent = pid + ' / ' + id + ' [' + (d.status || '') + ']';
  let parts = [];
  if (d.informal) parts.push('=== Informal ===\n' + d.informal);
  if (d.cache) {
    parts.push('=== Latest Paper Cache (' + d.cache.verdict + ') ===\n' +
      (d.cache.outline && d.cache.outline.length ? 'Outline:\n- ' + d.cache.outline.join('\n- ') : '') +
      (d.cache.gaps && d.cache.gaps.length ? '\nGaps:\n- ' + d.cache.gaps.join('\n- ') : ''));
  }
  if (d.children && d.children.length) parts.push('=== Children ===\n' + d.children.join(', '));
  if (d.skeleton) parts.push('=== Parent Proof Skeleton (Split Assembly) ===\n' + d.skeleton);
  if (d.lean_stmt) parts.push('=== Lean Statement ===\n' + d.lean_stmt);
  if (d.proved_lean) parts.push('=== Proved Lean File (gate PASS) ===\n' + d.proved_lean);
  document.getElementById('modal-body').textContent = parts.join('\n\n') || '(empty)';
  document.getElementById('modal').style.display = 'block';
}
async function viewCall(id) {
  const res = await fetch('/api/call?id=' + encodeURIComponent(id));
  const data = await res.json();
  document.getElementById('modal-title').textContent = id + ' — output';
  document.getElementById('modal-body').textContent = data.text || '(empty)';
  document.getElementById('modal').style.display = 'block';
}

// Compute hierarchical DAG layout for one root
function layoutDag(nodesMap, rootId) {
  const NODE_W = 196, NODE_H = 74, H_GAP = 26, V_GAP = 54;
  const visited = new Set();
  const childrenOf = {};
  const depthOf = {};
  const widthUnits = {};

  function measure(id, d) {
    if (!nodesMap[id] || visited.has(id)) return 0;
    visited.add(id);
    depthOf[id] = d;
    const rawKids = (nodesMap[id].children || []).filter(c => nodesMap[c] && !visited.has(c));
    childrenOf[id] = rawKids;
    if (!rawKids.length) {
      widthUnits[id] = 1;
      return 1;
    }
    let sum = 0;
    for (const c of rawKids) sum += measure(c, d + 1);
    widthUnits[id] = Math.max(1, sum);
    return widthUnits[id];
  }

  measure(rootId, 0);
  const pos = {};
  const edges = [];

  function assign(id, leftUnit) {
    const w = widthUnits[id] || 1;
    const centerUnit = leftUnit + w / 2;
    pos[id] = {
      x: centerUnit * (NODE_W + H_GAP) - NODE_W / 2,
      y: depthOf[id] * (NODE_H + V_GAP),
    };
    let cursor = leftUnit;
    for (const c of (childrenOf[id] || [])) {
      assign(c, cursor);
      edges.push([id, c]);
      cursor += (widthUnits[c] || 1);
    }
  }
  assign(rootId, 0);

  let maxX = 0, maxY = 0;
  for (const id of Object.keys(pos)) {
    maxX = Math.max(maxX, pos[id].x + NODE_W);
    maxY = Math.max(maxY, pos[id].y + NODE_H);
  }
  return { pos, edges, NODE_W, NODE_H, width: maxX + 36, height: maxY + 36 };
}

function renderDagSvg(pid, nodesMap, rootId, activeByNode, cacheVerdicts) {
  const { pos, edges, NODE_W, NODE_H, width, height } = layoutDag(nodesMap, rootId);
  const padX = 18, padY = 18;
  const svgW = Math.max(260, Math.round(width * zoom));
  const svgH = Math.max(110, Math.round(height * zoom));

  let defs = `<defs>
    <marker id="arr-ok-${pid}-${rootId}" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#22c55e" />
    </marker>
    <marker id="arr-def-${pid}-${rootId}" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#4b607f" />
    </marker>
    <marker id="arr-dead-${pid}-${rootId}" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#ef4444" />
    </marker>
  </defs>`;

  let edgesSvg = '';
  for (const [u, v] of edges) {
    const p1 = pos[u], p2 = pos[v];
    const x1 = p1.x + padX + NODE_W / 2, y1 = p1.y + padY + NODE_H;
    const x2 = p2.x + padX + NODE_W / 2, y2 = p2.y + padY;
    const midY = (y1 + y2) / 2;
    const childStatus = nodesMap[v].status;
    let stroke = '#4b607f', marker = `arr-def-${pid}-${rootId}`;
    if (childStatus === 'PROVED') { stroke = '#22c55e'; marker = `arr-ok-${pid}-${rootId}`; }
    else if (childStatus === 'DEAD' || childStatus === 'BLOCKED') { stroke = '#ef4444'; marker = `arr-dead-${pid}-${rootId}`; }
    edgesSvg += `<path d="M ${x1} ${y1} C ${x1} ${midY}, ${x2} ${midY}, ${x2} ${y2}" fill="none" stroke="${stroke}" stroke-width="1.8" marker-end="url(#${marker})" />`;
  }

  let nodesSvg = '';
  for (const id of Object.keys(pos)) {
    const n = nodesMap[id];
    const p = pos[id];
    const x = p.x + padX, y = p.y + padY;
    const c = statusColor(n.status);
    const active = activeByNode[id] || [];
    const isActive = active.length > 0;
    const label = shortLemmaName(n);
    const shortLabel = label.length > 26 ? label.slice(0, 25) + '…' : label;
    const cv = cacheVerdicts[id];
    const meta = `v:${n.visits} a:${n.attempts}` + (cv && cv.verdict ? ` · ${cv.verdict}` : '') + (n.skeleton ? ' · skel✓' : '');

    let activeBadge = '';
    if (isActive) {
      const rolesTxt = active.map(a => a.role.replace('paper.', '')).join(' + ');
      const elap = fmtElapsed(active[0].started_at);
      activeBadge = `
        <rect class="halo" x="${x - 4}" y="${y - 4}" width="${NODE_W + 8}" height="${NODE_H + 8}" rx="12"
              fill="none" stroke="#06b6d4" stroke-width="2.6" />
        <rect x="${x + 8}" y="${y - 12}" width="${NODE_W - 16}" height="18" rx="9" fill="#06b6d4" />
        <text x="${x + NODE_W / 2}" y="${y + 0.5}" text-anchor="middle" font-size="10" font-weight="700" fill="#04121b" class="mono">● ${esc(rolesTxt)} ${elap}</text>`;
    }

    nodesSvg += `<g class="dag-node ${isActive ? 'active' : ''}" onclick="onNodeClick('${esc(pid)}','${esc(id)}')">
      ${activeBadge}
      <rect class="box" x="${x}" y="${y}" width="${NODE_W}" height="${NODE_H}" rx="9"
            fill="${c.fill}" stroke="${c.stroke}" stroke-width="1.6" />
      <text x="${x + 10}" y="${y + 20}" font-size="12.5" font-weight="700" fill="#e6edf7" class="mono">${esc(id)}</text>
      <text x="${x + NODE_W - 10}" y="${y + 20}" text-anchor="end" font-size="10" font-weight="700" fill="${c.text}" class="mono">${esc(n.status)}</text>
      <text x="${x + 10}" y="${y + 40}" font-size="11" fill="#cbd5e1" class="mono">${esc(shortLabel)}</text>
      <text x="${x + 10}" y="${y + 58}" font-size="10.5" fill="#8fa1ba" class="mono">${esc(meta)}</text>
    </g>`;
  }

  return `<svg width="${svgW}" height="${svgH}" viewBox="0 0 ${width} ${height}" xmlns="http://www.w3.org/2000/svg">
    ${defs}${edgesSvg}${nodesSvg}
  </svg>`;
}

function renderBlueprints(s) {
  if (activeDrag) {
    pendingRender = true;
    return;
  }
  document.querySelectorAll('.dag-wrap').forEach(el => {
    const key = el.dataset.dagKey;
    if (key) dagScrollPos[key] = { left: el.scrollLeft, top: el.scrollTop };
  });
  const bpDiv = document.getElementById('blueprints');
  const bpKeys = Object.keys(s.blueprints || {}).sort();
  if (!bpKeys.length) {
    bpDiv.innerHTML = '<span class="sub">아직 blueprint 없음</span>';
    return;
  }
  const activeByNode = {};
  for (const a of (s.active_calls || [])) {
    if (a.node && a.node !== '*') {
      (activeByNode[a.node] = activeByNode[a.node] || []).push(a);
    }
  }
  if (s.dram && s.dram.node && !activeByNode[s.dram.node] && s.procs && s.procs.length > 0) {
    activeByNode[s.dram.node] = [{ role: s.dram.action || 'ACTIVE', started_at: null }];
  }

  bpDiv.innerHTML = bpKeys.map(pid => {
    const bp = s.blueprints[pid];
    const nodesMap = bp.nodes || {};
    const roots = [bp.target_root_id, bp.negation_root_id].filter(r => r && nodesMap[r]);
    const graphs = roots.map(r => {
      const kindLabel = r === bp.negation_root_id ? 'Negation Tree' : 'Target Tree';
      const dagKey = `${pid}:${r}`;
      return `<div style="margin-bottom:10px;">
        <div class="sub mono" style="margin:0 0 6px 2px;">${kindLabel}: <b>${esc(r)}</b> <span style="opacity:.65;">(드래그로 이동 · ⌘/Ctrl+휠로 줌)</span></div>
        <div class="dag-wrap" data-dag-key="${esc(dagKey)}">${renderDagSvg(pid, nodesMap, r, activeByNode, s.cache_verdicts || {})}</div>
      </div>`;
    }).join('');
    return `<div style="margin-bottom:16px;">
      <div style="margin-bottom:8px;display:flex;align-items:center;gap:8px;">
        <b style="font-size:15px;">${esc(pid)}</b> ${statusPill(bp.outcome)}
        <span class="sub mono" style="margin:0;">노드 ${Object.keys(nodesMap).length}개</span>
      </div>
      ${graphs}
    </div>`;
  }).join('');
  attachDagDrag();
}

function renderLiveBanner(s) {
  const banner = document.getElementById('live-banner');
  const dot = document.getElementById('live-dot');
  const content = document.getElementById('live-content');
  const running = s.procs && s.procs.length > 0;
  const active = s.active_calls || [];

  if (!running) {
    banner.className = 'live-banner idle';
    dot.className = 'live-dot idle';
    content.innerHTML = '<span style="color:var(--red);font-weight:600;">STOPPED</span> · 현재 실행 중인 하네스 프로세스가 없습니다.';
    return;
  }
  banner.className = 'live-banner';
  dot.className = 'live-dot';

  if (active.length > 0) {
    const chips = active.map(a =>
      `<span class="live-chip mono">
        <b style="color:var(--cyan);">C${a.cycle}</b>
        <b>${esc(a.node === '*' ? 'SCHEDULER' : a.node)}</b>
        <span class="pill info">${esc(a.role)}</span>
        <span style="color:var(--muted);">${esc(a.pool)}${a.model ? '/' + esc(a.model) : ''}</span>
        <b style="color:var(--amber);">${fmtElapsed(a.started_at)}</b>
      </span>`
    ).join('');
    content.innerHTML = `<div style="display:flex;flex-wrap:wrap;align-items:center;gap:8px;"><b style="color:var(--cyan);font-size:12.5px;">지금 작업 중:</b>${chips}</div>`;
  } else if (s.dram) {
    content.innerHTML = `<b style="color:var(--cyan);">지금 작업 중:</b> <span class="mono">C${s.dram.cycle} · ${esc(s.dram.pid)} / <b>${esc(s.dram.node)}</b> (${esc(s.dram.action)})</span>`;
  } else {
    content.innerHTML = `<b style="color:var(--green);">RUNNING</b> · 게이트 검증 / 조립 / 다음 사이클 준비 중...`;
  }
}

async function refresh() {
  try {
    const res = await fetch('/api/state');
    const s = await res.json();
    lastState = s;
    document.getElementById('run-id').textContent = s.run_id;
    const running = s.procs && s.procs.length > 0;
    const sp = document.getElementById('status-pill');
    sp.textContent = running ? 'RUNNING' : 'STOPPED';
    sp.className = 'pill ' + (running ? 'run' : 'stop');
    document.getElementById('proc-info').textContent = running
      ? s.procs.map(p => 'PID ' + p.pid + ' (' + p.etime + ')').join(' · ')
      : '실행 중인 프로세스 없음';
    document.getElementById('calls-total').textContent = fmtNum(s.calls_total);
    document.getElementById('events-total').textContent = fmtNum(s.events_total);
    document.getElementById('viol-total').textContent = fmtNum(s.violations_total);
    const t = s.total_tokens;
    document.getElementById('tok-total').textContent = fmtNum(t.input + t.output);
    document.getElementById('tok-sub').textContent =
      'in ' + fmtNum(t.input) + ' · out ' + fmtNum(t.output) + ' · think ' + fmtNum(t.reasoning);
    document.getElementById('dram-info').textContent = s.dram
      ? '활성 작업: C' + s.dram.cycle + ' ' + s.dram.pid + ' / ' + s.dram.node + ' (' + s.dram.action + ')'
      : 'DRAM: idle';

    renderLiveBanner(s);
    renderBlueprints(s);

    document.getElementById('calls-body').innerHTML = (s.calls_recent || []).map(c =>
      `<tr>
        <td class="mono">${c.cycle}</td>
        <td class="mono">${esc(c.call_id)}</td>
        <td class="mono">${esc(c.role)}</td>
        <td class="mono">${esc(c.pool)}<div class="sub">${esc(c.model)}</div></td>
        <td>${badge(c.exit)}</td>
        <td class="mono">${(c.duration_s || 0).toFixed(1)}s</td>
        <td><a class="btn" onclick="viewCall('${esc(c.call_id)}')">보기</a></td>
      </tr>`
    ).join('');

    document.getElementById('events-body').innerHTML = (s.events_recent || []).map(e =>
      `<tr><td class="mono">${e.cycle}</td><td class="mono">${esc(e.pid)}</td><td class="mono">${esc(e.node || '-')}</td><td class="mono">${esc(e.event)}</td></tr>`
    ).join('');

    document.getElementById('lab-log').textContent = s.lab_log_tail || '(empty)';
    document.getElementById('updated').textContent = '마지막 갱신: ' + new Date().toLocaleTimeString() + ' (2초마다 자동)';
  } catch (err) {
    document.getElementById('updated').textContent = '갱신 오류: ' + err;
  }
}
refresh();
setInterval(refresh, 2000);
</script>
</body>
</html>
"""


def make_handler(run_dir: Path):
    class Handler(BaseHTTPRequestHandler):
        def log_message(self, format: str, *args: Any) -> None:
            return

        def _send(self, code: int, content_type: str, body: bytes) -> None:
            self.send_response(code)
            self.send_header("Content-Type", content_type)
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self) -> None:
            parsed = urlparse(self.path)
            if parsed.path == "/":
                self._send(200, "text/html; charset=utf-8", HTML_PAGE.encode("utf-8"))
                return
            if parsed.path == "/api/state":
                payload = json.dumps(_snapshot(run_dir), ensure_ascii=False).encode("utf-8")
                self._send(200, "application/json; charset=utf-8", payload)
                return
            if parsed.path == "/api/node":
                qs = parse_qs(parsed.query)
                pid = (qs.get("pid") or [""])[0]
                nid = (qs.get("id") or [""])[0]
                bp_p = run_dir / "ssd" / "blueprint" / f"{pid}.json"
                if not pid.isalnum() or not bp_p.is_file():
                    self._send(404, "application/json", b'{"error":"not found"}')
                    return
                bp = json.loads(bp_p.read_text(encoding="utf-8"))
                node = (bp.get("nodes") or {}).get(nid)
                if not node:
                    self._send(404, "application/json", b'{"error":"node not found"}')
                    return
                res_p = run_dir / "ssd" / "results" / pid / f"{nid}.lean"
                proved = res_p.read_text(encoding="utf-8", errors="replace") if res_p.is_file() else None
                cache_p = run_dir / "cache" / pid / f"{nid}.json"
                cache = _read_json(cache_p)
                out = {
                    "id": nid,
                    "status": node.get("status"),
                    "informal": node.get("informal"),
                    "children": node.get("children") or [],
                    "skeleton": node.get("skeleton"),
                    "lean_stmt": node.get("lean_stmt"),
                    "proved_lean": proved,
                    "cache": cache,
                }
                self._send(200, "application/json; charset=utf-8", json.dumps(out, ensure_ascii=False).encode("utf-8"))
                return
            if parsed.path == "/api/call":
                qs = parse_qs(parsed.query)
                cid = (qs.get("id") or [""])[0]
                if not cid.isalnum():
                    self._send(400, "application/json", b'{"text":"invalid id"}')
                    return
                out_p = run_dir / "archive" / "calls" / f"{cid}.output.txt"
                raw_p = run_dir / "archive" / "calls" / f"{cid}.raw.txt"
                text = ""
                if out_p.is_file() and out_p.stat().st_size > 0:
                    text = out_p.read_text(encoding="utf-8", errors="replace")
                elif raw_p.is_file():
                    text = "[output.txt empty — showing raw.txt]\n\n" + raw_p.read_text(encoding="utf-8", errors="replace")
                payload = json.dumps({"id": cid, "text": text}, ensure_ascii=False).encode("utf-8")
                self._send(200, "application/json; charset=utf-8", payload)
                return
            self._send(404, "text/plain; charset=utf-8", b"Not Found")

    return Handler


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--run-dir", required=True)
    ap.add_argument("--port", type=int, default=8787)
    args = ap.parse_args()
    run_dir = Path(args.run_dir).resolve()
    srv = ThreadingHTTPServer(("127.0.0.1", args.port), make_handler(run_dir))
    print(f"Dashboard listening on http://127.0.0.1:{args.port} for {run_dir}", flush=True)
    srv.serve_forever()


if __name__ == "__main__":
    main()
