"""Paper 4 outer loop (scripts/p4/driver.py): the state machine and the rules no model may bend.

Agents, Lean builds and the harness run are faked; everything else is the real driver.
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import sys
from pathlib import Path

import pytest

SPEC = importlib.util.spec_from_file_location(
    "p4_driver", Path(__file__).parents[1] / "scripts" / "p4" / "driver.py")
p4 = importlib.util.module_from_spec(SPEC)
sys.modules["p4_driver"] = p4
SPEC.loader.exec_module(p4)

TARGET = "import Mathlib\n\ndef FooStatement : Prop := True\n\ntheorem target : FooStatement := sorry\n"
NV = "import Mathlib\n\ntheorem nv : True := trivial\n"


def row(rid: str, gate: str, **kw) -> dict:
    return {"id": rid, "gate": gate, "track": "mandatory", "state": "OPEN", "statement": f"stmt {rid}",
            "lean_required": gate != "N", "evidence": [], **kw}


class Fake(p4.Driver):
    """Scripted director: `script[tag]` is a function run in place of the agent session."""

    def __init__(self, args, script) -> None:
        super().__init__(args)
        self.script, self.calls = script, []

    def agent(self, kind, prompt, *, cwd, tag, timeout, expect=None):
        self.calls.append((kind, tag))
        self.script.get(tag, lambda d: None)(self)
        self.check_integrity()
        return "ok"

    def build_modules(self, modules, log_to):
        return []

    def lean_check(self, path):
        return True, ""

    def sync_library(self):
        pass

    def run_harness(self):
        run = self.runs / f"p4-{self.wave_dir().name}"
        outcomes = {str(p["pid"]): "SOLVED" for p in self.plan().get("problems", [])}
        for pid in outcomes:
            res = run / "ssd" / "results" / pid
            res.mkdir(parents=True, exist_ok=True)
            (res / f"{pid}.root.lean").write_text(TARGET.replace(":= sorry", ":= trivial"))
        p4.write_json(run / "final_state.json", {"outcomes": outcomes})


def make(tmp_path: Path, script, **over) -> Fake:
    tree = tmp_path / "p4"
    (tree / "contract").mkdir(parents=True)
    contract = tree / "contract" / "P4_LOCK.md"
    contract.write_text("the contract")
    argv = ["--contract-sha", hashlib.sha256(b"the contract").hexdigest(), "--tree", str(tree),
            "--lean-clone", str(tmp_path / "clone"), "--lean-main", str(tmp_path / "main"),
            "--runs-dir", str(tmp_path / "runs"), "--max-waves", "1"]
    for k, v in over.items():
        argv += [f"--{k.replace('_', '-')}", str(v)]
    return Fake(p4.parse(argv), script)


def phase0(d: Fake) -> None:
    lib = d.clone / "Library" / "P4"
    lib.mkdir(parents=True, exist_ok=True)
    (lib / "Definitions.lean").write_text("def X := 1\n")
    (lib / "Targets.lean").write_text("def FooStatement : Prop := True\n")
    (d.tree / "phase0").mkdir(exist_ok=True)
    (d.tree / "phase0" / "SCOPE.md").write_text("scope")
    p4.write_json(d.ledger_path, {"rows": [row(f"{g}.1", g) for g in "SUHRBCXNV"]})


def plan(*pids: str, rows=("U.1",)):
    def write(d: Fake) -> None:
        for pid in pids:
            pdir = d.wave_dir() / "problems" / pid
            pdir.mkdir(parents=True, exist_ok=True)
            (pdir / "Target.lean").write_text(TARGET)
            (pdir / "NonVacuity.lean").write_text(NV)
            (pdir / "informal.md").write_text("why")
            (pdir / "lit_brief.md").write_text("refs")
        p4.write_json(d.wave_dir() / "plan.json",
                      {"problems": [{"pid": p, "row_ids": list(rows)} for p in pids], "tasks": []})
    return write


def audit_pass(d: Fake) -> None:
    p4.write_json(d.wave_dir() / "statement_audit_0.json",
                  {str(p["pid"]): {"verdict": "PASS"} for p in d.plan()["problems"]})


def edit_ledger(fn):
    def apply(d: Fake) -> None:
        ledger = p4.read_json(d.ledger_path)
        fn(ledger["rows"])
        p4.write_json(d.ledger_path, ledger)
    return apply


def rows_of(d: Fake) -> dict:
    return {r["id"]: r for r in p4.read_json(d.ledger_path)["rows"]}


def test_full_wave_closes_a_row_on_verified_lean_evidence(tmp_path: Path) -> None:
    def harvest(rows):
        r = next(x for x in rows if x["id"] == "U.1")
        r["state"], r["evidence"] = "DISCHARGED", [{"type": "lean", "run": "p4-w01", "pid": "P4UTREE"}]

    d = make(tmp_path, {"phase0_draft": phase0, "w01_plan": plan("P4UTREE"), "w01_stmt_audit0": audit_pass,
                        "w01_harvest": edit_ledger(harvest)})
    assert d.main() == 0
    assert rows_of(d)["U.1"]["state"] == "DISCHARGED"
    assert d.state["dry_waves"] == 0 and d.state["status"].startswith("CHECKPOINT: wave limit")
    assert (d.clone / "Library" / "P4" / "W01_P4UTREE.lean").read_text().count("theorem p4utree_target") == 1
    assert "U.1" not in (d.tree / "RESUME.md").read_text().split("## Open rows")[1]


def test_closure_without_verifiable_evidence_is_reverted(tmp_path: Path) -> None:
    def harvest(rows):
        for r in rows:
            if r["id"] == "H.1":  # claims a run that never happened
                r["state"], r["evidence"] = "DISCHARGED", [{"type": "lean", "run": "p4-w09", "pid": "P4NOPE"}]
            if r["id"] == "B.1":  # Lean-mandatory row closed on a paper task
                r["state"], r["evidence"] = "DISCHARGED", [{"type": "task", "wave": "w01", "tid": "T1"}]

    d = make(tmp_path, {"phase0_draft": phase0, "w01_plan": plan("P4UTREE"), "w01_stmt_audit0": audit_pass,
                        "w01_harvest": edit_ledger(harvest)})
    d.main()
    rows = rows_of(d)
    assert rows["H.1"]["state"] == "OPEN" and rows["B.1"]["state"] == "OPEN"  # back to what they were
    assert d.state["dry_waves"] == 1


def test_finish_line_cannot_be_edited_or_deleted(tmp_path: Path) -> None:
    def harvest(rows):
        rows[:] = [r for r in rows if r["id"] != "C.1"]  # delete a row
        next(r for r in rows if r["id"] == "H.1")["statement"] = "an easier statement"
        next(r for r in rows if r["id"] == "X.1")["track"] = "stretch"
        rows.append(row("Z.9", "U"))  # new "mandatory" row with no refutation behind it
        rows.append({**row("U.1g", "U"), "track": "stretch", "generalizes": "U.1"})

    d = make(tmp_path, {"phase0_draft": phase0, "w01_plan": plan("P4UTREE"), "w01_stmt_audit0": audit_pass,
                        "w01_harvest": edit_ledger(harvest)})
    d.main()
    rows = rows_of(d)
    assert "C.1" in rows and rows["H.1"]["statement"] == "stmt H.1" and rows["X.1"]["track"] == "mandatory"
    assert rows["Z.9"]["track"] == "stretch" and rows["U.1g"]["track"] == "stretch"


def test_rejected_and_broken_problems_are_dropped_before_the_run(tmp_path: Path) -> None:
    def write_plan(d: Fake) -> None:
        plan("P4GOOD", "P4NOTHM", "P4AUDITBAD")(d)
        (d.wave_dir() / "problems" / "P4NOTHM" / "NonVacuity.lean").write_text("example : True := trivial\n")

    def audit(d: Fake) -> None:
        live = [str(p["pid"]) for p in d.plan()["problems"]]
        out = {p: {"verdict": "REJECT" if p == "P4AUDITBAD" else "PASS", "reasons": "weaker"} for p in live}
        for name in ("statement_audit_0.json", "statement_audit_1.json"):
            p4.write_json(d.wave_dir() / name, out)

    d = make(tmp_path, {"phase0_draft": phase0, "w01_plan": write_plan, "w01_stmt_audit0": audit,
                        "w01_stmt_audit1": audit})
    d.main()
    final = p4.read_json(d.runs / "p4-w01" / "final_state.json")
    assert list(final["outcomes"]) == ["P4GOOD"]
    assert set(d.plan()["dropped"]) == {"P4NOTHM", "P4AUDITBAD"}


def test_stretch_problems_are_capped_while_mandatory_rows_are_open(tmp_path: Path) -> None:
    def write_plan(d: Fake) -> None:
        ledger = p4.read_json(d.ledger_path)
        ledger["rows"].append({**row("U.1g", "U"), "track": "stretch"})
        p4.write_json(d.ledger_path, ledger)
        plan("P4SA", "P4SB", "P4SC", "P4SD", rows=("U.1g",))(d)

    d = make(tmp_path, {"phase0_draft": phase0, "w01_plan": write_plan, "w01_stmt_audit0": audit_pass})
    d.main()
    assert len(p4.read_json(d.runs / "p4-w01" / "final_state.json")["outcomes"]) == 1  # 25% of 4


def test_contract_tampering_blocks(tmp_path: Path) -> None:
    def tamper(d: Fake) -> None:
        phase0(d)
        d.contract.write_text("an easier contract")

    d = make(tmp_path, {"phase0_draft": tamper})
    with pytest.raises(p4.Blocked):
        d.main()


def test_frozen_definitions_cannot_change_later(tmp_path: Path) -> None:
    def bad_plan(d: Fake) -> None:
        f = d.clone / "Library" / "P4" / "Definitions.lean"
        f.chmod(0o644)
        f.write_text("def X := 2\n")

    d = make(tmp_path, {"phase0_draft": phase0, "w01_plan": bad_plan})
    with pytest.raises(p4.Blocked):
        d.main()


def test_restart_resumes_at_the_unfinished_step(tmp_path: Path) -> None:
    def crash(d: Fake) -> None:
        raise RuntimeError("provider down")

    script = {"phase0_draft": phase0, "w01_plan": crash}
    d = make(tmp_path, script)
    with pytest.raises(RuntimeError):
        d.main()
    script["w01_plan"] = plan("P4UTREE")
    script["w01_stmt_audit0"] = audit_pass
    d2 = Fake(d.a, script)  # a fresh process: state comes from STATE.json
    assert d2.main() == 0
    assert [t for _, t in d2.calls if t.startswith("phase0")] == []  # phase 0 is not redone
    assert json.loads((d2.tree / "STATE.json").read_text())["wave"] == 1


def test_same_error_twice_stops_for_good(tmp_path):
    import pytest
    d = p4.Driver.__new__(p4.Driver)
    d.tree, d.state_path, d.ledger_path = tmp_path, tmp_path / "STATE.json", tmp_path / "ledger.json"
    d.state, d._log_lock, d.current_step = {"done": []}, __import__("threading").Lock(), "phase0.freeze"
    assert d.crashed(RuntimeError("ledger row T.1: bad state or track")) is False
    assert d.crashed(RuntimeError("something else")) is False  # a different error starts over
    assert d.crashed(RuntimeError("something else")) is True
    assert d.state["status"].startswith("BLOCKED: same error twice")
    d.check_integrity = lambda: None
    d.step("ok", lambda: None)  # a step that succeeds clears the record
    assert "last_crash" not in d.state
    with pytest.raises(KeyError):
        d.state["last_crash"]


def test_wrap_closes_scopes_the_file_left_open():
    body = "import A\nopen B\n\n/-- doc -/\nnoncomputable section\nnamespace X\ndef a := 1\nend X\nmutual\ndef f := 1\nend\ntheorem t : True := trivial\n"
    out = p4.wrap_in_namespace(body, "P4.W03_P4Z")
    assert out.startswith("import A\nopen B\n\n\nnamespace P4.W03_P4Z\n")
    assert out.rstrip().endswith("theorem t : True := trivial\n\nend\nend P4.W03_P4Z")
    plain = p4.wrap_in_namespace("import A\ntheorem t : True := trivial\n", "W01_P4Y")
    assert plain.rstrip().endswith("trivial\n\nend W01_P4Y")


def test_until_review_preserves_external_blocks_and_resume(tmp_path):
    d = make(tmp_path, {}, max_wall_hours=1, max_tokens=1, max_dry_waves=1)
    d.a.until_review = True
    d.state.update(wave=13, dry_waves=5, started_at="2025-01-01T00:00:00+00:00")
    d.tokens_spent = lambda: (700_000_000, 0)
    external = row("V.5.1", "V", state="BLOCKED")
    p4.write_json(d.ledger_path, {"rows": [row("C.6", "C"), external]})
    assert d.stop_reason() is None
    d.write_resume("RUNNING")
    assert "--until-review" in (d.tree / "RESUME.md").read_text()
    p4.write_json(d.ledger_path, {"rows": [external]})
    assert d.stop_reason() == "WAITING_FOR_REVIEW: blocked mandatory rows: V.5.1"
    p4.write_json(d.ledger_path, {"rows": [row("C.6", "C", state="DISCHARGED")]})
    assert d.stop_reason().startswith("CANDIDATE_READY")


def test_silent_gpt_and_active_gpt(tmp_path):
    out, err, rc = p4.run_agent_process([sys.executable, "-c", "import time; time.sleep(8)"],
                                        tmp_path, None, 4, True, startup=0.1)
    assert rc == 124 and "startup timeout" in err
    out, err, rc = p4.run_agent_process([sys.executable, "-c",
        "import time; print(input(), flush=True); time.sleep(.6); print('ok')"],
        tmp_path, "hello", 4, True, startup=.4, idle=2)
    assert rc == 0 and out == "hello\nok\n"


def test_multi_routes_and_failover(tmp_path, monkeypatch):
    d = make(tmp_path, {}, claude_after=9999999999)
    assert [route[0] for route in d.agent_routes("director", "")] == [d.a.gpt_model, d.a.gemini_model]
    d.a.claude_after = 0
    assert [route[0] for route in d.agent_routes("director", "")] == [
        d.a.worker_model, d.a.gpt_model, d.a.gemini_model]
    responses = iter([("", "quota", 1), ("", "timeout", 124), ('{"result":"done"}', "", 0)])
    monkeypatch.setattr(p4, "run_agent_process", lambda *args: next(responses))
    monkeypatch.setattr(d, "check_integrity", lambda: None)
    assert p4.Driver.agent(d, "director", "prompt", cwd=tmp_path, tag="test", timeout=1) == "done"


def test_inner_router_single_provider_outage():
    from harness.pools.router import load_router, RoleKind
    for unavailable in ("claude", "gemini", "codex"):
        router = load_router(p4.REPO / "configs/pools.p4.multi.json")
        for key in {"claude": ["opus", "sonnet"], "gemini": ["gemini", "gemini_skeptic"],
                    "codex": ["codex"]}[unavailable]:
            router.report_rate_limited(key)
        used = [router.adapter_for(role)[0] for role in (
            RoleKind.PAPER_SKETCH_A, RoleKind.PAPER_SKETCH_B, RoleKind.REDTEAM)]
        assert len(set(used)) == 3


def test_fable_plans_and_claude_takes_gemini_failures(tmp_path, monkeypatch):
    d = make(tmp_path, {}, claude_after=0)
    recorded = []
    def respond(argv, *args):
        recorded.append(argv[argv.index("--model") + 1])
        if argv[0] == d.a.agy_cmd:
            return "", "quota", 1
        return '{"result":"ok"}', "", 0
    monkeypatch.setattr(p4, "run_agent_process", respond)
    monkeypatch.setattr(d, "check_integrity", lambda: None)
    for kind, tag in [("director", "w13_plan"), ("director", "w13_audit_repair"),
                      ("director", "w13_harvest"), ("auditor_a", "a"), ("auditor_b", "b")]:
        assert p4.Driver.agent(d, kind, "test", cwd=tmp_path, tag=tag, timeout=1) == "ok"
    assert recorded == ["claude-fable-5-2", "claude-fable-5-2", "opus",
                        d.a.gemini_skeptic_model, "sonnet", d.a.gemini_model, "opus"]
