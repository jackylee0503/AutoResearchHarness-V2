#!/usr/bin/env python3
"""Task 4 diagnostic paper session: where does the proof of Theorem 4 break under reflective oracles?

Two mathematicians (A = codex, B = gemini) write independent diagnoses, attack each other's, revise,
and a synthesizer writes a Korean summary. Paper only: no Lean target is produced.

Reuses the v1 harness agent runner (gate/agent_run.py, budget pools). Agents run read-only inside the
GrainOfTruth Lean repo; any file they change there is reverted. Outputs go to
research/got/sessions/task4-<stamp>/ in this repo.

    python3 research/got/sessions/task4_diagnosis.py [--step-timeout 2700]
"""
from __future__ import annotations

import argparse
import hashlib
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime
from pathlib import Path

GATE = Path("/Users/ljyai/Desktop/RSI is REAL/gate")
LEAN_REPO = GATE.parent / "GrainOfTruth"
HERE = Path(__file__).resolve().parent
V2_GOT = HERE.parent
sys.path.insert(0, str(GATE))
import agent_run  # noqa: E402
import budget  # noqa: E402

POOLS = ["codex", "gemini", "agy_claude", "claude_code"]

BRIEF = f"""\
You are a research mathematician in a PAPER session. The current directory is the GrainOfTruth Lean 4
repository (read-only for you: do NOT create or edit any file; edits are reverted). Answer in Markdown only.
You may read files anywhere and run read-only commands. If you can access the web, you may read the
arXiv originals. Label every claim as [verified: source + location] or [inference].

## Background
Theorem 4 (Lean: GrainOfTruth/Games/FiniteGames.lean, `t3_finite_proof`, fully proved):
  for every m×n game G in the class RewardableZeroCounterGame (zero counter column (G1), positive best
  response (G2), stage cap v (G3), rewardability v+γ (G4)) and every machine U satisfying Def 2 below,
  there is ε>0 such that for every δ∈[0,1) and every computable (possibly randomized) policy π there are a
  history h and a computable policy ρ with π-mass(h)>0, evidence(h)>0 and
  (1−δ)V^π(h) + ε < (1−δ)V^ρ(h).
  - Prior: P_U = Σ_p 2^(−|p|) ν_p over deterministic, possibly partial programs p; missing mass =
    termination with reward 0 (semimeasure).
  - Def 1: π computable = computable rational approximations of π(h)(a) to precision 2^(−k).
  - Def 2: prefix-free dom; (i) every computable deterministic opponent is some eval(p,·);
    (ii) for every computable f: H→H a fixed string q with eval(qp,h) = eval(p,f(h)).
  - Proof ideas: opponent K simulates π; fixed-prefix wrapper q (finiteMarkerCut) moves consistent mass
    to continuations that keep rewarding (beats "hell twins" that terminate after a deviation);
    square-marker block replay detects computably certified mixing and either rewards a selected
    support path and punishes departures, or leaves the safe continuation with low value.

Known positive results: Leike–Taylor–Fallenstein 2016 (arXiv:1609.05058) and Wyeth–Hutter–Leike–Taylor
2025 (arXiv:2508.16245): with a (limit-computable) reflective oracle O, Bayes-optimal policies for
l.s.c. priors over the class M^O_refl are O-computable (LTF Thm 22), and Thompson-sampling agents converge
to ε-Nash. LTF complete each semimeasure to a measure using O (§3.2); LTF say their class violates
Nachbar's purity condition.

## Read first
- GrainOfTruth/Games/FiniteGames.lean (definitions in the first ~200 lines; then the proof structure:
  utm_finite_dichotomy, detected_mixture_loss, undetected_safe_value, utm_wrapped_marker_value_lower)
- research/literature/logs/2026-12-03/reflective_oracles_recent.md (full-text extracts of LTF16, FTC15,
  FST15, Wyeth 2025)
- research/literature/01_문헌별_정리.md §8–9 and research/drafts/T3/20261205-1402/B_revised.md §0
- {V2_GOT}/PLAN.md (the research plan; §2 hypothesis table H1–H6, §4 hypotheses)

## The question (Task 4)
Relativize the proof of Theorem 4 to the LTF/Wyeth setting: agents and opponents are O-computable,
the prior is an l.s.c. mixture over M^O_refl (completed to measures), with LTF's discount assumptions.
Since LTF Thm 22 gives an O-computable Bayes-optimal policy, the relativized proof must break somewhere.
Find exactly where, and what that says about what the oracle is really needed for.

Two hypotheses to test (do not assume either):
- H5 (sampling vs probability): K cannot approximate an O-machine's action probabilities, so detection
  fails. Counterpoint: O answers "is P(T outputs 1) > p?" with randomness only at exact equality, so binary
  search may give approximations.
- B (completion): O's completion of semimeasures to measures removes the termination = reward 0 semantics,
  hence the hell twins (obstacle 1) and the role of (G1). If so, the oracle's essential job is completion,
  and the central open cell is T2: measure-valued beliefs + computable randomized policy + patient δ.
Also check: discount assumptions (LTF: computable summable γ, normalized; ours: geometric δ, normalized),
the optimality notion (exact Bayes optimality w.r.t. own prior vs uniform ε-optimality at reachable
histories), and whether LTF's prior is universal in the sense of Def 2 (does (ii) hold?).
"""

DIAGNOSE = BRIEF + """
## TASK: write your own independent diagnosis. Required sections
## 0. Verdict table
| item | survives relativization to O? (SURVIVES / BREAKS / UNCLEAR) | confidence % | one line |
Rows: Def 1 (computable π), K simulates π, detection/certified support, wrapper q (Def 2(ii)),
universality (Def 2(i)), termination = 0 / evidence, (G1), uniform optimality notion, discounting, ρ computable.
## 1. Inventory — every step of the proof of Theorem 4 that uses computability of π, the semimeasure
   semantics, prefix compilation/universality, computability of ρ, or (G1)–(G4); give Lean names.
## 2. The break point(s) — the precise step, why it fails under LTF definitions, and a small concrete
   example if possible (e.g. matching pennies between LTF agents).
## 3. Verdicts on H5 and B — with the computation or argument.
## 4. Map — fill this table with possible / impossible / open, each with a source or argument:
   beliefs {semimeasure, measure, measure completed by O} × agents {computable, X-computable for a Turing
   oracle X, O-computable} × patience {myopic, patient}.
## 5. Next targets — 1–3 precise theorem statements (all quantifiers) that would settle the most
   important open cell, each with an expected verdict and confidence. Include whether Theorem 4
   relativizes to every Turing oracle X (Task 3A) and what could obstruct that.
At most ~3000 words. One solid analysis beats many vague ones.
"""

ATTACK = BRIEF + """
## ROLE: adversarial referee. Below is another mathematician's diagnosis. Break it.
Check: claims about LTF/Wyeth definitions actually match the papers; the claimed break point really
breaks (and the others really survive); the H5 / B verdicts follow; the map entries have sources;
proposed targets are not already known (Nachbar 1997/2005, Norman 2022, LH 2015/2018, Leike thesis 5.13)
and not trivially false (dogmatic priors, ex ante optimality).
Output:
## Verdict: SOUND / REPAIRABLE / WRONG
## Objections — numbered; severity (FATAL / MAJOR / MINOR), exact step, counterexample or source, repair.
## What is solid — the parts you could not break.
<<<DIAGNOSIS
{text}
DIAGNOSIS>>>
"""

REVISE = BRIEF + """
## ROLE: author revising your diagnosis after a hostile referee report.
For every objection: FIXED (show the fix), CONCEDED (say exactly what changes), or REBUTTED (with the
argument). Then give the full revised diagnosis with the same sections (## 0 … ## 5).
<<<YOUR_DIAGNOSIS
{text}
YOUR_DIAGNOSIS>>>
<<<REFEREE
{attack}
REFEREE>>>
"""

SYNTH = BRIEF + """
## ROLE: synthesizer. Two independent diagnoses were each attacked by the other author and revised.
Write the report for the human researcher IN KOREAN (math symbols as usual). Be honest about what is
unresolved; keep [verified]/[inference] labels.
## 0. 결론 표 — 항목별(정의 1, K의 시뮬레이션, 감지, 래퍼, 보편성, 종료=0, (G1), 최적성 개념, 할인, ρ):
   O로 상대화하면 살아남는지/깨지는지, 두 진단이 일치하는지.
## 1. 끊기는 지점 — 정확한 단계와 이유.
## 2. 가설 판정 — H5, B 각각: 참/거짓/미정, 근거.
## 3. 지도 — 믿음 × 에이전트 × 인내심 표 (가능/불가능/미정, 출처).
## 4. 다음 타깃 후보 — 정확한 진술 1~3개, 예상 판정·확신도, 과제 3A(튜링 오라클 상대화) 포함.
## 5. 해결 안 된 반론 — 수정본이 해결 못 한 레드팀 반론, 원문 요지 그대로.
## 6. 다음 행동 — PLAN.md를 어떻게 고칠지, 무엇을 먼저 확인할지.
<<<A (revised, author pool: {pa})
{a}
A>>>
<<<ATTACK_ON_A
{att_a}
ATTACK_ON_A>>>
<<<B (revised, author pool: {pb})
{b}
B>>>
<<<ATTACK_ON_B
{att_b}
ATTACK_ON_B>>>
"""


def log(msg: str) -> None:
    print(f"[task4 {datetime.now():%H:%M:%S}] {msg}", flush=True)


def repo_state() -> dict[str, str]:
    """Map each dirty/untracked path in the Lean repo to a content hash."""
    out = subprocess.run(["git", "-C", str(LEAN_REPO), "status", "--porcelain", "-uall"],
                         capture_output=True, text=True, check=True).stdout
    state = {}
    for line in out.splitlines():
        path = line[3:].strip('"')
        f = LEAN_REPO / path
        state[path] = hashlib.sha256(f.read_bytes()).hexdigest() if f.is_file() else "-"
    return state


def revert_new_edits(before: dict[str, str]) -> None:
    after = repo_state()
    for path, h in after.items():
        if path in before and before[path] == h:
            continue
        if path in before:  # was already dirty before the session; cannot restore safely
            log(f"WARNING: agent changed pre-existing dirty file {path}; left as is")
            continue
        tracked = subprocess.run(["git", "-C", str(LEAN_REPO), "ls-files", "--error-unmatch", path],
                                 capture_output=True).returncode == 0
        if tracked:
            subprocess.run(["git", "-C", str(LEAN_REPO), "checkout", "--", path], check=True)
        else:
            (LEAN_REPO / path).unlink(missing_ok=True)
        log(f"reverted agent edit: {path}")


def ask(label: str, role: str, prompt: str, prefer: str, timeout: int) -> tuple[str, str]:
    others = [p for p in POOLS if p != prefer]
    exclude = others if budget.pick(role, others) else []  # use `prefer` if it is available
    log(f"{label}: start (prefer {prefer})")
    r = agent_run.run_role(role, prompt, exclude=exclude, timeout=timeout)
    ok = r["status"] == "ok" and r["final"].strip()
    log(f"{label}: {r['status']} on {r.get('pool')}")
    if r["status"] == "tamper":
        raise SystemExit(f"{label}: agent modified protected gate files")
    return (r["final"] if ok else f"(step {label} failed: status={r['status']})"), (r.get("pool") or "-")


def pair(jobs: list[tuple]) -> list[tuple[str, str]]:
    before = repo_state()
    with ThreadPoolExecutor(max_workers=len(jobs)) as ex:
        out = list(ex.map(lambda j: ask(*j), jobs))
    revert_new_edits(before)
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--step-timeout", type=int, default=2700)
    ap.add_argument("--resume", help="existing session dir name; reuse finished steps")
    a = ap.parse_args()
    t = a.step_timeout

    out = HERE / (a.resume or f"task4-{datetime.now():%Y%m%d-%H%M}")
    out.mkdir(parents=True, exist_ok=True)
    log(f"output: {out}")

    def save(name: str, text: str, who: str) -> None:
        (out / f"{name}.md").write_text(f"<!-- {name} · {who} · {datetime.now():%Y-%m-%d %H:%M} -->\n\n{text}\n",
                                        encoding="utf-8")

    def load(name: str) -> tuple[str, str] | None:
        f = out / f"{name}.md"
        if not f.is_file():
            return None
        raw = f.read_text(encoding="utf-8")
        head, body = raw.split("-->\n\n", 1)
        if body.startswith("(step "):
            return None
        return body.rstrip("\n"), head.split("·")[1].strip()

    def step(names: list[str], jobs: list[tuple]) -> list[tuple[str, str]]:
        cached = [load(n) for n in names]
        if all(cached):
            log(f"reuse {names}")
            return cached  # type: ignore[return-value]
        res = pair(jobs)
        for n, (text, pool) in zip(names, res):
            save(n, text, pool)
        return res

    budget.cmd_start_window(probe=False)
    try:
        (da, pa), (db, pb) = step(["A_diagnosis", "B_diagnosis"], [
            ("A 진단", "mathematician", DIAGNOSE, "codex", t),
            ("B 진단", "mathematician", DIAGNOSE, "gemini", t)])
        (att_a, _), (att_b, _) = step(["A_attack", "B_attack"], [
            ("A 공격", "mathematician", ATTACK.format(text=da), "gemini", t),
            ("B 공격", "mathematician", ATTACK.format(text=db), "codex", t)])
        (ra, pa), (rb, pb) = step(["A_revised", "B_revised"], [
            ("A 수정", "mathematician", REVISE.format(text=da, attack=att_a), "codex", t),
            ("B 수정", "mathematician", REVISE.format(text=db, attack=att_b), "gemini", t)])
        step(["synthesis"], [("종합", "planner",
                              SYNTH.format(a=ra, att_a=att_a, b=rb, att_b=att_b, pa=pa, pb=pb), "gemini", t)])
        (out / "README.md").write_text("\n".join([
            f"# 과제 4 진단 세션 {out.name}", "",
            "- 먼저 읽기: [synthesis.md](synthesis.md)",
            "- A는 B 작성자가, B는 A 작성자가 공격했다.",
            *[f"  - [{n}]({n}.md)" for n in ("A_diagnosis", "A_attack", "A_revised",
                                              "B_diagnosis", "B_attack", "B_revised")]]) + "\n", encoding="utf-8")
        log("done")
        return 0
    finally:
        if budget.load_window():
            budget.cmd_end_window()


if __name__ == "__main__":
    sys.exit(main())
