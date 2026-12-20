#!/usr/bin/env python3
"""Paper 4 outer loop: contract -> Phase 0 -> waves (plan, check, audit, run, tasks, harvest).

The harness proves one locked `Target.lean` at a time. This driver is the layer above it: it asks
a director model to turn the external contract into an obligation ledger and into waves of harness
problems and non-Lean tasks, runs them, and feeds the results back. It is a plain state machine;
every step is recorded in STATE.json, so killing and restarting it resumes at the unfinished step.

What the driver decides itself, never a model:
  * the contract bytes (checked against the sponsor's SHA-256 before and after every agent call),
  * the frozen Phase 0 definitions and target types (same check),
  * whether a ledger row may be marked DISCHARGED (only with evidence the driver can verify),
  * how many problems a wave may spend on stretch rows, and every budget.

Exit codes: 0 CHECKPOINT or CANDIDATE_READY (clean stop, see RESUME.md), 3 BLOCKED (integrity),
1 crash (launch.sh restarts it).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import signal
import shlex
import shutil
import subprocess
import sys
import threading
import time
from datetime import UTC, datetime
from pathlib import Path

from harness.pools.adapters.codex import _parse_json_or_jsonl

REPO = Path(__file__).resolve().parents[2]
PROMPTS = Path(__file__).resolve().parent / "prompts"
HOME = Path.home()

AGENT_TOOLS = "Read,Edit,Write,Bash,WebSearch,WebFetch"
# The gate ledger keys problems by pid alone, across all runs. The P4 prefix keeps Paper 4 locks
# from replacing the locks of Papers 2-3.
PID_RE = re.compile(r"^P4[A-Z0-9]{1,10}$")
ID_RE = re.compile(r"^[A-Za-z0-9_.-]+$")
BANNED_LEAN = re.compile(r"^\s*(axiom|#eval|initialize|run_cmd|unsafe|@\[implemented_by|@\[extern)\b", re.M)
# "separate-verdict": rows with their own verdict (the token test T); never scheduled, never counted.
TRACKS = ("mandatory", "stretch", "separate-verdict")
ROW_STATES = {"OPEN", "IN_PROGRESS", "DISCHARGED", "REFUTED", "BLOCKED"}


def wrap_in_namespace(body: str, ns: str) -> str:
    """`body` with everything after its leading imports placed in `namespace ns`. Scopes the file
    leaves open at its end (Lean allows an unclosed `noncomputable section`) are closed first."""
    lines = body.splitlines()
    i = 0
    while i < len(lines) and (lines[i].startswith(("import", "open")) or not lines[i].strip()):
        i += 1
    stack: list[str] = []
    for line in lines[i:]:
        m = re.match(r"(?:(?:public|private|noncomputable|meta)\s+)*(section|namespace|mutual)\b\s*(\S*)", line)
        if m:
            stack.append("" if m.group(1) == "mutual" else m.group(2))
        elif re.match(r"end\b", line) and stack:
            stack.pop()
    closing = [f"end {name}".rstrip() for name in reversed(stack)]
    return ("\n".join(lines[:i]) + f"\n\nnamespace {ns}\n\n" + "\n".join(lines[i:]).rstrip()
            + "\n\n" + "\n".join([*closing, f"end {ns}"]) + "\n")


class Blocked(RuntimeError):
    """Integrity failure. The driver stops and does not restart."""


def now() -> str:
    return datetime.now(UTC).isoformat(timespec="seconds")


def sha_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path: Path, default=None):
    if not path.is_file():
        return default
    return json.loads(path.read_text(encoding="utf-8"))


def write_json(path: Path, data) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    tmp.replace(path)


def run_agent_process(argv, cwd, prompt, timeout, codex, startup=180, idle=1200):
    """Bound startup and JSON event silence separately from the total proof budget."""
    env = {**os.environ, "CLAUDE_CODE_DISABLE_AUTO_MEMORY": "1"}  # workers must not leave notes for later calls
    proc = subprocess.Popen(argv, cwd=cwd, stdin=subprocess.PIPE if prompt is not None else subprocess.DEVNULL,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True, env=env)
    deadline = time.monotonic() + timeout
    data = prompt.encode() if prompt is not None else None
    size = 0
    while True:
        remaining = max(0, deadline - time.monotonic())
        window = min(remaining, idle if size else startup) if codex else remaining
        try:
            out, err = proc.communicate(data, timeout=window)
            rc = proc.returncode
            break
        except subprocess.TimeoutExpired as exc:
            data = None
            if codex and time.monotonic() < deadline and len(exc.output or b"") > size:
                size = len(exc.output)
                continue
            reason = "total" if time.monotonic() >= deadline else ("idle" if size else "startup")
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            out, err = proc.communicate()
            err += f"\n{reason} timeout after {window:g}s".encode()
            rc = 124
            break
    return out.decode(errors="replace"), err.decode(errors="replace"), rc


class Driver:
    def __init__(self, a: argparse.Namespace) -> None:
        self.a = a
        self.tree = Path(a.tree).expanduser().resolve()
        self.clone = Path(a.lean_clone).expanduser().resolve()
        self.main_lean = Path(a.lean_main).expanduser().resolve()
        self.runs = Path(a.runs_dir).expanduser().resolve()
        self.contract = self.tree / "contract" / "P4_LOCK.md"
        self.state_path = self.tree / "STATE.json"
        self.ledger_path = self.tree / "ledger.json"
        self.state = read_json(self.state_path) or {
            "started_at": now(), "done": [], "wave": 0, "dry_waves": 0, "frozen": {}, "status": "RUNNING",
        }
        self._log_lock = threading.Lock()

    # ---- bookkeeping --------------------------------------------------------
    def log(self, msg: str) -> None:
        line = f"{now()} {msg}"
        with self._log_lock:
            print(line, flush=True)
            with (self.tree / "driver.log").open("a", encoding="utf-8") as f:
                f.write(line + "\n")

    def save(self) -> None:
        write_json(self.state_path, self.state)

    def step(self, key: str, fn) -> None:
        """Run `fn` once. A step that raises is retried on the next start."""
        if key in self.state["done"]:
            return
        self.check_integrity()
        self.log(f"STEP {key} start")
        self.current_step = key
        fn()
        self.check_integrity()
        self.state["done"].append(key)
        self.state.pop("last_crash", None)
        self.save()
        self.log(f"STEP {key} done")

    def sh(self, argv: list[str], *, cwd: Path | None = None, timeout: float | None = None,
           log_to: Path | None = None) -> subprocess.CompletedProcess:
        try:
            proc = subprocess.run(argv, cwd=cwd, capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired as exc:
            proc = subprocess.CompletedProcess(argv, 124, exc.stdout or "", f"timeout after {timeout}s")
        if log_to is not None:
            log_to.parent.mkdir(parents=True, exist_ok=True)
            with log_to.open("a", encoding="utf-8") as f:
                f.write(f"$ {' '.join(argv)}\n{proc.stdout}\n{proc.stderr}\n[exit {proc.returncode}]\n")
        return proc

    # ---- integrity ----------------------------------------------------------
    def check_integrity(self) -> None:
        if not self.contract.is_file() or sha_file(self.contract) != self.a.contract_sha:
            raise Blocked("contract missing or SHA-256 mismatch")
        for path, sha in self.state["frozen"].items():
            p = Path(path)
            if not p.is_file() or sha_file(p) != sha:
                raise Blocked(f"frozen file changed: {path}")

    def freeze(self, path: Path) -> None:
        path.chmod(0o444)
        self.state["frozen"][str(path)] = sha_file(path)

    # ---- agents -------------------------------------------------------------
    def agent_routes(self, kind: str, prompt: str) -> list[tuple[str, list[str], bool]]:
        def gemini(model: str) -> tuple[str, list[str], bool]:
            return (model, [self.a.agy_cmd, "--output-format", "json", "--model", model,
                            "--disable-slash-commands", "--dangerously-skip-permissions", "--sandbox",
                            "--add-dir", str(self.tree), f"--print={prompt}"], False)

        if self.a.gpt_gemini:
            gpt = (self.a.gpt_model, [
                self.a.codex_cmd, "-a", "never", "exec", "--ephemeral", "--json",
                "--skip-git-repo-check", "--sandbox", "workspace-write",
                "--add-dir", str(self.tree), "--add-dir", str(self.clone),
                "--model", self.a.gpt_model, "-",
            ], True)
            high, medium = gemini(self.a.gemini_model), gemini(self.a.gemini_skeptic_model)
            if self.a.claude_after is None:
                return [{"auditor_a": medium, "auditor_b": high}.get(kind, gpt)]
            opus = (self.a.worker_model, [self.a.claude_cmd, "-p", "--output-format", "json",
                    "--no-session-persistence", "--allowedTools", AGENT_TOOLS,
                    "--add-dir", str(self.tree), "--add-dir", str(self.clone),
                    "--model", self.a.worker_model], True)
            def claude_variant(model: str) -> tuple[str, list[str], bool]:
                return (model, [*opus[1][:-1], model], True)

            fable = claude_variant(self.a.director_model)
            sonnet = claude_variant("sonnet")
            routes = {"planner": [fable, opus, gpt, high],
                      "director": [opus, gpt, high], "worker": [gpt, opus, high],
                      "auditor_a": [medium, sonnet, opus, gpt],
                      "auditor_b": [high, opus, sonnet, gpt]}[kind]
            return [r for r in routes if r[1][0] != self.a.claude_cmd or time.time() >= self.a.claude_after]

        claude = [self.a.claude_cmd, "-p", "--output-format", "json", "--no-session-persistence",
                  "--allowedTools", AGENT_TOOLS, "--add-dir", str(self.tree), "--add-dir", str(self.clone)]
        ladder: list[tuple[str, list[str], bool]] = []
        if kind == "director":
            ladder.append((self.a.director_model,
                           [*claude, "--model", self.a.director_model, "--fallback-model", self.a.worker_model], True))
        if kind == "auditor_b" and self.a.gemini_model and time.time() >= self.a.gemini_after:
            ladder.append(gemini(self.a.gemini_model))
        ladder.append((self.a.worker_model, [*claude, "--model", self.a.worker_model], True))
        return ladder

    def agent(self, kind: str, prompt: str, *, cwd: Path, tag: str, timeout: float,
              expect: Path | None = None) -> str:
        """One headless agent session. kind: director | worker | auditor_a | auditor_b.
        `expect` is a file the session must leave behind; without it the call counts as failed.
        Retries with backoff while the configured provider is down."""
        if (self.a.claude_after is not None and kind == "director"
                and re.fullmatch(r"w[0-9]+_(?:plan|repair[0-9]+|audit_repair[0-9]*)", tag)):
            kind = "planner"
        agents = self.tree / "agents"
        agents.mkdir(exist_ok=True)

        delay, deadline = 300.0, time.time() + self.a.agent_wait_max
        attempt = max((int(path.name.removesuffix(".raw.txt").rsplit(".", 1)[-1])
                       for path in agents.glob(f"{tag}.[0-9]*.raw.txt")), default=0)
        while True:
            for label, argv, via_stdin in self.agent_routes(kind, prompt):
                attempt += 1
                t0 = time.time()
                try:
                    self.log(f"agent {tag} attempt {attempt} via {label} start")
                    out, err, rc = run_agent_process(argv, cwd, prompt if via_stdin else None,
                                                     timeout, argv[0] == self.a.codex_cmd)
                except OSError as exc:
                    out, err, rc = "", str(exc), 127
                self.check_integrity()
                if self.a.gpt_gemini and argv[0] == self.a.codex_cmd:
                    events = _parse_json_or_jsonl(out)
                    completed = next((e for e in reversed(events) if e.get("type") == "turn.completed"), {})
                    messages = [e["item"].get("text") for e in events
                                if e.get("type") == "item.completed" and e.get("item", {}).get("type") == "agent_message"]
                    data = {**completed, "result": messages[-1] if messages else "",
                            "is_error": not completed or any(e.get("type") == "turn.failed" for e in events)}
                else:
                    try:
                        data = json.loads(out)
                    except json.JSONDecodeError:
                        data = {}
                ok = rc == 0 and isinstance(data, dict) and bool(data) and not (
                    data.get("is_error") or data.get("error") or data.get("status") == "ERROR")
                ok = ok and (expect is None or expect.is_file())
                rec = {"ts": now(), "tag": tag, "kind": kind, "requested_model": label, "attempt": attempt,
                       "ok": ok, "returncode": rc, "duration_s": round(time.time() - t0, 1),
                       # Raw provider usage, never estimated. Absent means unknown, not zero.
                       "usage": data.get("usage") if isinstance(data, dict) else None,
                       "model_usage": (data.get("modelUsage") or data.get("stats")) if isinstance(data, dict) else None}
                (agents / f"{tag}.{attempt}.raw.txt").write_text(f"{out}\n[stderr]\n{err}", encoding="utf-8")
                with (agents / "calls.jsonl").open("a", encoding="utf-8") as f:
                    f.write(json.dumps(rec, ensure_ascii=False) + "\n")
                if ok:
                    text = data.get("result") or data.get("response") or ""
                    return text if isinstance(text, str) else json.dumps(text)
                self.log(f"agent {tag} via {label} failed (exit {rc}); trying next")
            if time.time() + delay > deadline:
                raise RuntimeError(f"agent {tag}: every provider failed for {self.a.agent_wait_max}s")
            self.log(f"agent {tag}: all providers failed, sleeping {int(delay)}s")
            time.sleep(delay)
            delay = min(delay * 2, 3600.0)

    def prompt(self, name: str, **kw: str) -> str:
        text = (PROMPTS / f"{name}.md").read_text(encoding="utf-8")
        common = {"TREE": str(self.tree), "CLONE": str(self.clone), "CONTRACT": str(self.contract),
                  "LEDGER": str(self.ledger_path), "WAVE": f"w{self.state['wave']:02d}",
                  "WAVE_DIR": str(self.wave_dir()), "MAX_PROBLEMS": str(self.a.max_problems),
                  "MAX_TASKS": str(self.a.max_tasks), "STRETCH_SHARE": str(self.a.stretch_share),
                  "DRY_WAVES": str(self.state["dry_waves"])}
        for k, v in {**common, **kw}.items():
            text = text.replace("{{" + k + "}}", v)
        return text

    def wave_dir(self) -> Path:
        return self.tree / "waves" / f"w{self.state['wave']:02d}"

    # ---- lean helpers -------------------------------------------------------
    def lean_check(self, path: Path) -> tuple[bool, str]:
        proc = self.sh(["lake", "env", "lean", str(path)], cwd=self.clone, timeout=1800)
        return proc.returncode == 0, (proc.stdout + proc.stderr)[-3000:]

    def build_modules(self, modules: set[str], log_to: Path) -> list[str]:
        failed = []
        for mod in sorted(modules):
            if self.sh(["lake", "build", mod], cwd=self.clone, timeout=7200, log_to=log_to).returncode != 0:
                failed.append(mod)
        return failed

    def sync_library(self) -> None:
        """New Library/P4 modules go to the main project too, then the single global Library lock
        is refreshed. Every gate verify compares against that lock and deletes what it doesn't list."""
        src, dst = self.clone / "Library" / "P4", self.main_lean / "Library" / "P4"
        if not src.is_dir():
            return
        dst.mkdir(parents=True, exist_ok=True)
        for f in src.rglob("*.lean"):
            target = dst / f.relative_to(src)
            target.parent.mkdir(parents=True, exist_ok=True)
            if not target.is_file() or target.read_bytes() != f.read_bytes():
                if target.is_file():
                    target.chmod(0o644)
                shutil.copy2(f, target)
        log = self.tree / "logs" / "library_lock.log"
        for proj in (self.main_lean, self.clone):
            proc = self.sh([self.a.gate_cmd, "lock", "--library", "--lean-proj", str(proj), "--replace"],
                           cwd=Path(self.a.gate_repo), timeout=600, log_to=log)
            if proc.returncode != 0:
                raise RuntimeError(f"gate lock --library failed for {proj}; see {log}")

    # ---- phase 0 ------------------------------------------------------------
    def phase0(self) -> None:
        p0 = self.tree / "phase0"
        p0.mkdir(exist_ok=True)
        defs = self.clone / "Library" / "P4" / "Definitions.lean"
        targets = self.clone / "Library" / "P4" / "Targets.lean"

        def draft() -> None:
            self.agent("director", self.prompt("phase0_draft"), cwd=self.tree, tag="phase0_draft",
                       timeout=self.a.director_timeout)
            self.require_phase0(defs, targets)

        def audit() -> None:
            self.agent("auditor_a", self.prompt("phase0_audit", OUT=str(p0 / "audit_A.md"), ROLE="skeptic"),
                       cwd=self.tree, tag="phase0_audit_A", timeout=self.a.worker_timeout,
                       expect=p0 / "audit_A.md")
            self.agent("auditor_b", self.prompt("phase0_audit", OUT=str(p0 / "audit_B.md"), ROLE="replication"),
                       cwd=self.tree, tag="phase0_audit_B", timeout=self.a.worker_timeout,
                       expect=p0 / "audit_B.md")

        def revise() -> None:
            self.agent("director", self.prompt("phase0_revise"), cwd=self.tree, tag="phase0_revise",
                       timeout=self.a.director_timeout)
            self.require_phase0(defs, targets)

        def freeze() -> None:
            self.require_phase0(defs, targets)
            self.validate_ledger(first=True)
            baseline = p0 / "ledger_baseline.json"
            shutil.copy2(self.ledger_path, baseline)
            for f in (defs, targets, baseline, p0 / "SCOPE.md"):
                self.freeze(f)
            self.sync_library()
            self.save()

        self.step("phase0.draft", draft)
        self.step("phase0.audit", audit)
        self.step("phase0.revise", revise)
        self.step("phase0.freeze", freeze)

    def require_phase0(self, defs: Path, targets: Path) -> None:
        for f in (defs, targets, self.tree / "phase0" / "SCOPE.md", self.ledger_path):
            if not f.is_file():
                raise RuntimeError(f"phase 0 output missing: {f}")
        for f in (defs, targets):
            if BANNED_LEAN.search(f.read_text(encoding="utf-8")):
                raise RuntimeError(f"{f.name} uses a banned construct (axiom/#eval/unsafe/...)")
        failed = self.build_modules({"Library.P4.Definitions", "Library.P4.Targets"},
                                    self.tree / "logs" / "phase0_build.log")
        if failed:
            raise RuntimeError(f"phase 0 modules do not build: {failed}")
        if "sorry" in defs.read_text(encoding="utf-8"):
            raise RuntimeError("Definitions.lean contains sorry")

    # ---- ledger -------------------------------------------------------------
    def validate_ledger(self, *, first: bool = False) -> int:
        """Enforce what a model may not decide. Returns the number of DISCHARGED/REFUTED rows."""
        ledger = read_json(self.ledger_path)
        if not isinstance(ledger, dict) or not isinstance(ledger.get("rows"), list):
            raise RuntimeError("ledger.json must be an object with a 'rows' list")
        rows = {}
        for row in ledger["rows"]:
            rid = row.get("id")
            if not isinstance(rid, str) or not ID_RE.match(rid) or rid in rows:
                raise RuntimeError(f"ledger row id invalid or duplicated: {rid!r}")
            if row.get("state") not in ROW_STATES or row.get("track") not in TRACKS:
                raise RuntimeError(f"ledger row {rid}: bad state or track")
            rows[rid] = row
        changed = False
        if first:
            letters = {str(r.get("gate", ""))[:1] for r in rows.values() if r["track"] == "mandatory"}
            missing = set("SUHRBCXNV") - letters
            if missing:
                raise RuntimeError(f"ledger has no mandatory row for gates: {sorted(missing)}")
        else:
            base = {r["id"]: r for r in read_json(self.tree / "phase0" / "ledger_baseline.json")["rows"]}
            prev = {r["id"]: r for r in (read_json(self.tree / "ledger.prev.json") or {"rows": []})["rows"]}
            for rid, b in base.items():
                if rid not in rows:  # rows are never deleted
                    ledger["rows"].append(prev.get(rid, b))
                    rows[rid] = ledger["rows"][-1]
                    changed = True
                    self.log(f"ledger: restored deleted row {rid}")
                    continue
                for key in ("statement", "track", "gate", "lean_required"):
                    if rows[rid].get(key) != b.get(key):  # the finish line cannot be edited
                        rows[rid][key] = b.get(key)
                        changed = True
                        self.log(f"ledger: reverted edit of {rid}.{key}")
            for rid, row in rows.items():
                if rid not in base and row["track"] == "mandatory" and not row.get("replaces"):
                    row["track"] = "stretch"  # only a recorded refutation adds mandatory rows
                    changed = True
            for rid, row in rows.items():
                if row["state"] in ("DISCHARGED", "REFUTED") and not self.evidence_ok(row):
                    row["state"] = prev.get(rid, {}).get("state", "IN_PROGRESS")
                    if row["state"] in ("DISCHARGED", "REFUTED"):
                        row["state"] = "IN_PROGRESS"
                    row.setdefault("driver_notes", []).append(f"{now()}: closure rejected, evidence not verifiable")
                    changed = True
                    self.log(f"ledger: rejected closure of {rid}")
        if changed:
            write_json(self.ledger_path, ledger)
        return sum(1 for r in rows.values() if r["state"] in ("DISCHARGED", "REFUTED"))

    def evidence_ok(self, row: dict) -> bool:
        """A row closes on a gate-passed harness root, or (paper-only rows) on a task both auditors
        passed. Rows that the contract wants in Lean need Lean evidence."""
        lean_ok = task_ok = False
        for ev in row.get("evidence") or []:
            if ev.get("type") == "lean":
                final = read_json(self.runs / str(ev.get("run")) / "final_state.json") or {}
                if final.get("outcomes", {}).get(str(ev.get("pid"))) in ("SOLVED", "DISPROVED"):
                    lean_ok = True
            elif ev.get("type") == "task":
                out = self.tree / "waves" / str(ev.get("wave")) / "tasks_out" / str(ev.get("tid"))
                verdicts = [(read_json(out / f"audit_{x}.json") or {}).get("verdict") for x in "AB"]
                if verdicts == ["PASS", "PASS"]:
                    task_ok = True
        return lean_ok if row.get("lean_required") else (lean_ok or task_ok)

    def open_mandatory(self) -> list[dict]:
        return [r for r in read_json(self.ledger_path)["rows"]
                if r["track"] == "mandatory" and r["state"] in ("OPEN", "IN_PROGRESS")]

    # ---- wave ---------------------------------------------------------------
    def plan(self) -> dict:
        return read_json(self.wave_dir() / "plan.json") or {"problems": [], "tasks": []}

    def check_problems(self) -> dict[str, str]:
        """Mechanical checks on what the director wrote. Returns {pid: reason} for the rejects."""
        wd, plan, bad = self.wave_dir(), self.plan(), {}
        rows = {r["id"]: r for r in read_json(self.ledger_path)["rows"]}
        probs = plan.get("problems", [])
        for p in probs:
            pid = str(p.get("pid", ""))
            pdir = wd / "problems" / pid
            target, nv = pdir / "Target.lean", pdir / "NonVacuity.lean"
            reason = None
            if not PID_RE.match(pid):
                reason = "pid must be P4 followed by 1-10 uppercase letters or digits"
            elif (self.runs / f"p4-{wd.name}" / "logs").exists():
                reason = None  # already running; checked before
            elif not all(r in rows for r in p.get("row_ids", [])) or not p.get("row_ids"):
                reason = "row_ids must name existing ledger rows"
            elif not all((pdir / f).is_file() for f in ("Target.lean", "NonVacuity.lean", "informal.md", "lit_brief.md")):
                reason = "Target.lean, NonVacuity.lean, informal.md and lit_brief.md are all required"
            else:
                t, n = target.read_text(encoding="utf-8"), nv.read_text(encoding="utf-8")
                if not re.search(r"^theorem target\b[\s\S]*:=\s*sorry\s*$", t, re.M):
                    reason = "Target.lean must end with `theorem target : ... := sorry`"
                elif t.count("sorry") != 1:
                    reason = "Target.lean may contain exactly one sorry (the target)"
                elif not re.search(r"^theorem\s", n, re.M):
                    reason = "NonVacuity.lean needs at least one `theorem` (example does not count)"
                elif "sorry" in n:
                    reason = "NonVacuity.lean must be fully proved"
                elif BANNED_LEAN.search(t) or BANNED_LEAN.search(n):
                    reason = "banned construct (axiom/#eval/unsafe/...)"
                else:
                    mods = set(re.findall(r"^import\s+(Library\.\S+)", t + "\n" + n, re.M))
                    failed = self.build_modules(mods, wd / "check.log")
                    if failed:
                        reason = f"imported modules do not build: {failed}"
                    else:
                        for f in (target, nv, pdir / "Negation.lean"):
                            if f.is_file() and reason is None:
                                ok, out = self.lean_check(f)
                                if not ok:
                                    reason = f"{f.name} does not compile:\n{out}"
            if reason:
                bad[pid] = reason
        if len(probs) > self.a.max_problems:
            for p in probs[self.a.max_problems:]:
                bad.setdefault(str(p.get("pid")), f"over the cap of {self.a.max_problems} problems per wave")
        if self.open_mandatory():  # stretch work is capped while mandatory rows are still open
            cap = int(self.a.stretch_share * max(1, len(probs)))
            stretch = [p for p in probs if all(rows.get(r, {}).get("track") == "stretch" for r in p.get("row_ids", []))]
            for p in stretch[cap:]:
                bad.setdefault(str(p.get("pid")), f"stretch share exceeded (cap {cap} this wave)")
        return bad

    def drop(self, pids: dict[str, str]) -> None:
        plan = self.plan()
        plan.setdefault("dropped", {}).update(pids)
        plan["problems"] = [p for p in plan.get("problems", []) if str(p.get("pid")) not in pids]
        write_json(self.wave_dir() / "plan.json", plan)

    def wave_plan(self) -> None:
        wd = self.wave_dir()
        (wd / "problems").mkdir(parents=True, exist_ok=True)
        (wd / "tasks").mkdir(exist_ok=True)
        self.agent("director", self.prompt("wave_plan"), cwd=self.tree, tag=f"{wd.name}_plan",
                   timeout=self.a.director_timeout)
        if not (wd / "plan.json").is_file():
            raise RuntimeError("director wrote no plan.json")
        for rnd in range(2):
            bad = self.check_problems()
            if not bad:
                break
            write_json(wd / f"check_failures_{rnd}.json", bad)
            self.agent("director", self.prompt("wave_repair", FAILURES=str(wd / f"check_failures_{rnd}.json")),
                       cwd=self.tree, tag=f"{wd.name}_repair{rnd}", timeout=self.a.director_timeout)
        bad = self.check_problems()
        if bad:
            self.log(f"dropping problems that still fail checks: {sorted(bad)}")
            self.drop(bad)

    def wave_audit(self) -> None:
        """A different model reads every statement against the contract before anything is locked."""
        wd = self.wave_dir()
        if not self.plan().get("problems"):
            return
        for rnd in range(2):
            out = wd / f"statement_audit_{rnd}.json"
            self.agent("auditor_a", self.prompt("statement_audit", OUT=str(out)), cwd=self.tree,
                       tag=f"{wd.name}_stmt_audit{rnd}", timeout=self.a.worker_timeout, expect=out)
            verdicts = read_json(out) or {}
            live = {str(p["pid"]) for p in self.plan()["problems"]}
            rejected = {pid: str(v.get("reasons", "")) for pid, v in verdicts.items()
                        if pid in live and isinstance(v, dict) and v.get("verdict") != "PASS"}
            rejected.update({pid: "auditor gave no verdict" for pid in live if pid not in verdicts})
            if not rejected:
                return
            if rnd == 0:
                write_json(wd / "audit_failures.json", rejected)
                self.agent("director", self.prompt("wave_repair", FAILURES=str(wd / "audit_failures.json")),
                           cwd=self.tree, tag=f"{wd.name}_audit_repair", timeout=self.a.director_timeout)
                bad = self.check_problems()
                if bad:
                    self.drop(bad)
            else:
                self.log(f"dropping problems the statement audit rejected twice: {sorted(rejected)}")
                self.drop(rejected)

    def wave_run(self) -> None:
        errors: list[BaseException] = []

        def tasks_safely() -> None:
            try:
                self.run_tasks()
            except BaseException as exc:  # surfaced after join; an integrity block must stop the driver
                errors.append(exc)

        tasks = threading.Thread(target=tasks_safely, name="tasks")
        tasks.start()
        try:
            self.run_harness()
        finally:
            tasks.join()
        if errors:
            raise errors[0]

    def run_harness(self) -> None:
        wd, probs = self.wave_dir(), self.plan().get("problems", [])
        if not probs:
            self.log("no Lean problems this wave")
            return
        run = self.runs / f"p4-{wd.name}"
        log = wd / "run.log"
        harness = self.a.harness_bin
        if not (run / "run_config.json").is_file():
            for p in probs:
                dst = run / "problems" / str(p["pid"])
                if not dst.exists():
                    shutil.copytree(wd / "problems" / str(p["pid"]), dst)
            init = [harness, "init", "--run-dir", str(run), "--stop-conditions", self.a.stop_conditions,
                    "--gate-repo", self.a.gate_repo, "--overwrite"]
            if self.a.allow_dirty:
                init.append("--allow-dirty")
            if self.sh(init, log_to=log).returncode != 0:
                raise RuntimeError(f"harness init failed; see {log}")
            for p in probs:
                lock = [self.a.gate_cmd, "lock", "--run-dir", str(run), "--pid", str(p["pid"]), "--replace"]
                if self.sh(lock, cwd=Path(self.a.gate_repo), log_to=log).returncode != 0:
                    raise RuntimeError(f"gate lock failed for {p['pid']}; see {log}")
        pools = self.a.pools
        if self.a.claude_after is not None and time.time() < self.a.claude_after:
            pools = str(REPO / "configs" / "pools.p4.before-claude.json")
        argv = ["env", f"HARNESS_BIN={harness}", str(REPO / "scripts" / "run_unattended.sh"),
                "--run-dir", str(run), "--lean-proj", str(self.clone),
                "--pools", pools, "--gate-cmd", self.a.gate_cmd, "--gate-repo", self.a.gate_repo,
                "--max-cycles", str(self.a.max_cycles), "--pool-wait-max", str(self.a.pool_wait_max)]
        if self.a.allow_dirty:
            argv.append("--allow-dirty")
        for attempt in range(1, 4):  # the run resumes from its event log
            proc = self.sh(argv, log_to=log)
            if (run / "final_state.json").is_file():
                return
            self.log(f"harness run attempt {attempt} ended without final_state (exit {proc.returncode})")
            time.sleep(120)
        self.log("harness run did not finish; harvesting what exists")

    def run_tasks(self) -> None:
        wd = self.wave_dir()
        for t in self.plan().get("tasks", [])[: self.a.max_tasks]:
            tid = str(t.get("tid", ""))
            brief = wd / "tasks" / f"{tid}.md"
            out = wd / "tasks_out" / tid
            if not ID_RE.match(tid) or not brief.is_file() or (out / "audit_B.json").is_file():
                continue
            out.mkdir(parents=True, exist_ok=True)
            try:
                if not (out / "RESULT.md").is_file():
                    self.agent("worker", self.prompt("task_worker", BRIEF=str(brief), OUT=str(out)), cwd=out,
                               tag=f"{wd.name}_{tid}_work", timeout=self.a.worker_timeout)
                if not (out / "RESULT.md").is_file():
                    continue
                for x, role in (("A", "skeptic"), ("B", "replication")):
                    if not (out / f"audit_{x}.json").is_file():
                        self.agent(f"auditor_{x.lower()}",
                                   self.prompt("task_audit", BRIEF=str(brief), OUT=str(out), ROLE=role,
                                               VERDICT=str(out / f"audit_{x}.json")),
                                   cwd=out, tag=f"{wd.name}_{tid}_audit{x}", timeout=self.a.worker_timeout,
                                   expect=out / f"audit_{x}.json")
            except Blocked:
                raise
            except Exception as exc:  # one task must not sink the wave
                self.log(f"task {tid} failed: {exc}")

    def package(self, wave: int, pid: str, log_to: Path) -> str | None:
        """Put a SOLVED root proof into Library/P4 as module W<NN>_<PID>. Returns a description when
        this call added the module, None when it already exists or cannot be built."""
        src = self.runs / f"p4-w{wave:02d}" / "ssd" / "results" / pid / f"{pid}.root.lean"
        mod = f"W{wave:02d}_{pid}"
        dst = self.clone / "Library" / "P4" / f"{mod}.lean"
        if dst.is_file() or not src.is_file():
            return None
        dst.parent.mkdir(parents=True, exist_ok=True)
        body = re.sub(r"^theorem target\b", f"theorem {pid.lower()}_target", src.read_text(encoding="utf-8"), flags=re.M)
        # Under `P4.` first (short names for importers). A proof that opens sibling P4 namespaces by
        # relative name can become ambiguous there, so the fallback is a root-level namespace, which
        # resolves names exactly as the harness saw them.
        for ns in (f"P4.{mod}", mod):
            dst.write_text(wrap_in_namespace(body, ns), encoding="utf-8")
            if not self.build_modules({f"Library.P4.{mod}"}, log_to):
                return f"Library.P4.{mod} (theorem {ns}.{pid.lower()}_target)"
        dst.unlink()
        self.log(f"packaging {pid} (w{wave:02d}) failed to build; result stays in {src}")
        return None

    def wave_harvest(self) -> None:
        wd = self.wave_dir()
        run = self.runs / f"p4-{wd.name}"
        outcomes = (read_json(run / "final_state.json") or {}).get("outcomes", {})
        packaged = {}
        # Earlier waves first: a proof whose packaging failed then is retried with the current wrapper.
        for wave in range(1, self.state["wave"] + 1):
            plan = read_json(self.tree / "waves" / f"w{wave:02d}" / "plan.json") or {}
            done = (read_json(self.runs / f"p4-w{wave:02d}" / "final_state.json") or {}).get("outcomes", {})
            for p in plan.get("problems", []):
                pid = str(p["pid"])
                if done.get(pid) != "SOLVED":
                    continue
                name = self.package(wave, pid, wd / "package.log")
                if name:
                    packaged[pid] = name
        write_json(wd / "harvest_input.json", {"run": run.name, "outcomes": outcomes, "packaged": packaged,
                                               "dropped": self.plan().get("dropped", {})})
        if packaged:
            self.sync_library()
        shutil.copy2(self.ledger_path, self.tree / "ledger.prev.json")
        before = self.validate_ledger()
        self.agent("director", self.prompt("wave_harvest", HARVEST=str(wd / "harvest_input.json")),
                   cwd=self.tree, tag=f"{wd.name}_harvest", timeout=self.a.director_timeout)
        after = self.validate_ledger()
        self.state["dry_waves"] = 0 if after > before else self.state["dry_waves"] + 1
        self.state.setdefault("history", []).append({"wave": wd.name, "closed_before": before, "closed_after": after,
                                                    "outcomes": outcomes, "ended_at": now()})
        self.save()

    # ---- budgets and stop ---------------------------------------------------
    def tokens_spent(self) -> tuple[int, int]:
        """(fresh input + output over every logged call, calls with no usage reported)."""
        total = unknown = 0
        for calls in self.runs.glob("p4-w*/logs/calls.jsonl"):
            for line in calls.read_text(encoding="utf-8").splitlines():
                t = json.loads(line).get("tokens") or {}
                if t.get("input") is None and t.get("output") is None:
                    unknown += 1
                total += (t.get("input") or 0) + (t.get("output") or 0)
        agents = self.tree / "agents" / "calls.jsonl"
        if agents.is_file():
            for line in agents.read_text(encoding="utf-8").splitlines():
                call = json.loads(line)
                u = call.get("usage")
                if not isinstance(u, dict) or all(u.get(k) is None for k in ("input_tokens", "output_tokens")):
                    unknown += 1
                    continue
                cached = u.get("cached_input_tokens") or 0
                cache_write = u.get("cache_creation_input_tokens") or u.get("cache_write_input_tokens") or 0
                total += max(0, (u.get("input_tokens") or 0) - cached) + cache_write + (u.get("output_tokens") or 0)
        return total, unknown

    def stop_reason(self) -> str | None:
        if not self.open_mandatory():
            blocked = [r["id"] for r in read_json(self.ledger_path)["rows"]
                       if r["track"] == "mandatory" and r["state"] == "BLOCKED"]
            if blocked:
                return "WAITING_FOR_REVIEW: blocked mandatory rows: " + ", ".join(blocked)
            return "CANDIDATE_READY: no open mandatory row (external adjudication still required)"
        if self.a.until_review:
            return None
        elapsed_h = (datetime.now(UTC) - datetime.fromisoformat(self.state["started_at"])).total_seconds() / 3600
        spent, _ = self.tokens_spent()
        if self.state["wave"] >= self.a.max_waves:
            return f"CHECKPOINT: wave limit {self.a.max_waves}"
        if elapsed_h >= self.a.max_wall_hours:
            return f"CHECKPOINT: wall clock {elapsed_h:.1f}h >= {self.a.max_wall_hours}h"
        if spent >= self.a.max_tokens:
            return f"CHECKPOINT: token budget {spent} >= {self.a.max_tokens}"
        if self.state["dry_waves"] >= self.a.max_dry_waves:
            return f"CHECKPOINT: {self.state['dry_waves']} waves in a row closed no ledger row"
        return None

    def write_resume(self, reason: str) -> None:
        rows = read_json(self.ledger_path, {"rows": []})["rows"]
        spent, unknown = self.tokens_spent()
        open_rows = [r for r in rows if r.get("state") in ("OPEN", "IN_PROGRESS", "BLOCKED")]
        launch = [str(REPO / "scripts" / "p4" / "launch.sh")]
        if self.a.claude_after is not None:
            launch.extend(["--claude-after", str(self.a.claude_after), "--director-model", self.a.director_model])
        if self.a.until_review:
            launch.append("--until-review")
        if self.a.gpt_gemini:
            launch.extend(["--gpt-gemini", "--harness-bin", self.a.harness_bin, "--pools", self.a.pools,
                           "--gpt-model", self.a.gpt_model, "--gemini-skeptic-model", self.a.gemini_skeptic_model,
                           "--gemini-model", self.a.gemini_model])
        lines = [f"# P4 RESUME ({now()})", "", f"Status: {reason}", "",
                 f"- Contract SHA-256: `{self.a.contract_sha}`",
                 f"- Waves finished: {self.state['wave']}; dry waves in a row: {self.state['dry_waves']}",
                 f"- Tokens (fresh input + output): {spent}; calls with unknown usage: {unknown}",
                 f"- Rows: {len(rows)} total, {len(open_rows)} not closed",
                 "- Maximum status without an external adjudicator is CANDIDATE.", "",
                 "## Frozen files", *[f"- `{p}` {s}" for p, s in self.state["frozen"].items()], "",
                 "## Open rows", *[f"- `{r['id']}` [{r['track']}/{r['state']}] next: {r.get('next_attack', '-')}"
                                   for r in open_rows], "",
                 "## Resume", "Raise the limit that stopped the run if needed, then:", "",
                 f"    {shlex.join(launch)}", ""]
        (self.tree / "RESUME.md").write_text("\n".join(lines), encoding="utf-8")

    def crashed(self, exc: BaseException) -> bool:
        """Record an uncaught error. True when the same step failed the same way before:
        retrying will not help, so the caller stops for good instead of letting the launcher loop."""
        sig = f"{getattr(self, 'current_step', 'startup')}: {type(exc).__name__}: {exc}"[:2000]
        last = self.state.get("last_crash") or {}
        count = last.get("count", 0) + 1 if last.get("sig") == sig else 1
        self.state["last_crash"] = {"sig": sig, "count": count, "at": now()}
        self.log(f"CRASH #{count} {sig}")
        if count < 2:
            self.save()
            return False
        self.state["status"] = f"BLOCKED: same error twice, not retrying. {sig}"
        self.save()
        self.log(self.state["status"])
        try:
            if self.ledger_path.is_file():
                self.write_resume(self.state["status"])
        except Exception as inner:  # noqa: BLE001 - the stop itself must not fail
            self.log(f"could not write RESUME.md: {inner}")
        return True

    # ---- main ---------------------------------------------------------------
    def main(self) -> int:
        self.check_integrity()
        if self.a.claude_after is not None:
            self.log(f"Three-provider fallback, planner={self.a.director_model}, Claude enabled from {datetime.fromtimestamp(self.a.claude_after, UTC)}, pools={self.a.pools}")
        elif self.a.gpt_gemini:
            self.log(f"Routing director/worker={self.a.gpt_model}, auditor_a={self.a.gemini_skeptic_model}, "
                     f"auditor_b={self.a.gemini_model}, pools={self.a.pools}, harness={self.a.harness_bin}")
        if self.a.until_review:
            self.log("Until review: outer wave, time, token and dry-wave limits disabled")
        self.phase0()
        while True:
            if self.state["wave"] == 0 or f"w{self.state['wave']:02d}.harvest" in self.state["done"]:
                reason = self.stop_reason()
                if reason:
                    self.state["status"] = reason
                    self.save()
                    self.write_resume(reason)
                    self.log(reason)
                    return 0
                self.state["status"] = "RUNNING"
                self.state["wave"] += 1
                self.save()
            w = f"w{self.state['wave']:02d}"
            self.step(f"{w}.plan", self.wave_plan)
            self.step(f"{w}.audit", self.wave_audit)
            self.step(f"{w}.run", self.wave_run)
            self.step(f"{w}.harvest", self.wave_harvest)
            self.write_resume("RUNNING")


def parse(argv: list[str] | None = None) -> argparse.Namespace:
    ws = HOME / "dev" / "experiment-workspace"
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--contract-sha", required=True, help="sponsor-supplied SHA-256 of P4_LOCK.md")
    p.add_argument("--tree", default=str(ws / "p4"))
    p.add_argument("--lean-clone", default=str(HOME / "dev" / "lean_clones" / "p4" / "lean_proj"))
    p.add_argument("--lean-main", default=str(ws / "lean_proj"))
    p.add_argument("--runs-dir", default=str(ws / "runs"))
    p.add_argument("--pools")
    p.add_argument("--stop-conditions", default=str(REPO / "configs" / "stop_conditions.p4.json"))
    p.add_argument("--gate-cmd", default=str(HOME / "dev" / "harness-gate" / ".venv" / "bin" / "gate"))
    p.add_argument("--gate-repo", default=str(HOME / "dev" / "harness-gate"))
    p.add_argument("--harness-bin", default=str(REPO / ".venv" / "bin" / "harness"))
    p.add_argument("--claude-cmd", default=str(HOME / ".local" / "bin" / "claude"))
    p.add_argument("--agy-cmd", default=str(HOME / ".local" / "bin" / "agy"))
    p.add_argument("--codex-cmd", default="codex")
    p.add_argument("--gpt-gemini", action="store_true", help="use GPT for writing and Gemini for auditing")
    p.add_argument("--claude-after", type=float, help="enable automatic fallback, add Claude at Unix time")
    p.add_argument("--gpt-model", default="gpt-6.2-sol")
    p.add_argument("--gemini-skeptic-model", default="gemini-4-neon-medium")
    p.add_argument("--director-model", default="claude-fable-5-2")
    p.add_argument("--worker-model", default="opus")
    p.add_argument("--gemini-model", default="", help="second auditor; empty = Claude only")
    p.add_argument("--gemini-after", type=float, default=0.0, help="unix time before which Gemini is not called")
    p.add_argument("--director-timeout", type=float, default=4 * 3600)
    p.add_argument("--worker-timeout", type=float, default=2 * 3600)
    p.add_argument("--agent-wait-max", type=float, default=12 * 3600, help="how long to keep retrying a dead provider")
    p.add_argument("--pool-wait-max", type=float, default=6 * 3600)
    p.add_argument("--max-cycles", type=int, default=1000)
    p.add_argument("--max-problems", type=int, default=6)
    p.add_argument("--max-tasks", type=int, default=3)
    p.add_argument("--stretch-share", type=float, default=0.25)
    p.add_argument("--until-review", action="store_true",
                   help="Ignore outer wave, time, token and dry-wave limits while mandatory work remains")
    p.add_argument("--max-waves", type=int, default=12)
    p.add_argument("--max-wall-hours", type=float, default=120.0)
    p.add_argument("--max-tokens", type=int, default=600_000_000)
    p.add_argument("--max-dry-waves", type=int, default=4)
    p.add_argument("--allow-dirty", action="store_true")
    args = p.parse_args(argv)
    if args.claude_after is not None:
        args.gpt_gemini = True
        if args.pools is None:
            args.pools = str(REPO / "configs" / "pools.p4.multi.json")
    if args.gpt_gemini and not args.gemini_model:
        args.gemini_model = "gemini-4-neon-high"
    if args.pools is None:
        args.pools = str(REPO / "configs" / "pools.p4.gpt-gemini.json" if args.gpt_gemini
                         else ws / "configs" / "pools.p4.json")
    return args


def main() -> int:
    d = Driver(parse())
    d.tree.mkdir(parents=True, exist_ok=True)
    pidfile = d.tree / "driver.pid"
    if pidfile.is_file():
        try:
            os.kill(int(pidfile.read_text()), 0)
            print("another driver is running on this tree", file=sys.stderr)
            return 3
        except (ValueError, ProcessLookupError, PermissionError):
            pass
    pidfile.write_text(str(os.getpid()))
    try:
        return d.main()
    except Blocked as exc:
        d.state["status"] = f"BLOCKED: {exc}"
        d.save()
        d.log(d.state["status"])
        if d.ledger_path.is_file():
            d.write_resume(d.state["status"])
        return 3
    except Exception as exc:
        if d.crashed(exc):
            return 3
        raise
    finally:
        pidfile.unlink(missing_ok=True)


if __name__ == "__main__":
    sys.exit(main())
