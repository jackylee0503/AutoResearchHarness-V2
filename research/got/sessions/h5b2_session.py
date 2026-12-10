#!/usr/bin/env python3
"""H5-B2 paper session: is the reflective-oracle class a witness that ONLY deterministic estimability
(DetEst / Purity) breaks under OUR hypotheses (exact-kernel SelfDom, CoversPure, uniform ε)?

Same protocol as task4_diagnosis.py: two mathematicians (A = codex, B = gemini) write independent
analyses, attack each other's, revise; a synthesizer writes a Korean report. Paper only.

Agents run read-only inside the v1 GrainOfTruth repo (edits there are reverted). Everything they need
from the running Batch 3 workspace is COPIED into <session>/context/ first, so they never touch
~/dev/experiment-workspace (a live harness run uses it).

    python3 research/got/sessions/h5b2_session.py [--step-timeout 2700] [--resume h5b2-YYYYmmdd-HHMM]
"""
from __future__ import annotations

import argparse
import shutil
import sys
import threading
import time
from datetime import datetime
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import task4_diagnosis as t4  # noqa: E402  (reuses ask/pair/revert + v1 agent runner)

GOT = HERE.parent
WS = Path.home() / "dev/experiment-workspace/lean_proj/Library/GrainOfTruth"
LIT_TXT = Path("/private/tmp/claude-501/s/717888366853/scratchpad/lit")

CONTEXT_FILES = {
    "H5_COMPLETION_CRITERIA.md": GOT / "H5_COMPLETION_CRITERIA_DRAFT.md",
    "BATCH5_H5_PAPER_PROOF.md": GOT / "BATCH5_H5_PAPER_PROOF.md",
    "BATCH3_3A_PAPER_PROOF.md": GOT / "BATCH3_3A_PAPER_PROOF.md",
    "lit16_H5_prior_art.md": GOT / "literature/16_H5_선점확인_2026-12-10.md",
    "lit01_literature_notes.md": GOT / "literature/01_문헌별_정리.md",
    "reflective_oracles_recent.md": GOT / "literature/logs/2026-12-03/reflective_oracles_recent.md",
    "PLAN.md": GOT / "PLAN.md",
    "PRIOR.md": GOT / "PRIOR.md",
    "lean_Task1b2.lean": WS / "Games/Task1b2.lean",
    "lean_LSCUniversalMixture.lean": WS / "Games/LSCUniversalMixture.lean",
    "lean_UniversalLSCImpossibility.lean": WS / "Games/UniversalLSCImpossibility.lean",
    "lean_Core_Computability.lean": WS / "Core/Computability.lean",
    "wyeth2025_fulltext.txt": LIT_TXT / "wyeth.txt",
    "ltf2016_fulltext.txt": LIT_TXT / "ltf.txt",
}


def brief(ctx: Path) -> str:
    return f"""\
You are a research mathematician in a PAPER session. The current directory is a Lean 4 repository that is
read-only for you: do NOT create or edit any file anywhere (edits are reverted). Do NOT read or touch
~/dev/experiment-workspace (a live run uses it). Everything you need is copied in {ctx}. Answer in Markdown
only. Label every claim [verified: source + location] or [inference].

## Read first (in {ctx})
- H5_COMPLETION_CRITERIA.md (the target: item H5-B2), BATCH5_H5_PAPER_PROOF.md §1 (definitions:
  ClosedClass 𝒞 with closures C1–C5, DetEst_𝒞, CoversPure_𝒞, SelfDom_𝒞, BRClosed), lit16_H5_prior_art.md.
- lean_LSCUniversalMixture.lean: our exact definitions of CoversComputablePureOpponents and
  PreprocessorSelfDominating (exact kernel equality `P.kernel (emb i) = wrapKernel f (P.kernel i)`, uniform
  constant c, injective emb) and the prefix-code construction (baseBits/wrapBits, evalKernel) that achieves
  them for computable classes.
- lean_Task1b2.lean (statement), lean_UniversalLSCImpossibility.lean, lean_Core_Computability.lean.
- ltf2016_fulltext.txt (Leike–Taylor–Fallenstein 2016: Def 2 reflective oracle, §2.2 completion by binary
  search on O(T,x,p), Def 18–19 value/optimal policy "for all histories", Prop 20, Thm 22, Cor 24) and
  wyeth2025_fulltext.txt (§8 Impossibility Results, pp. 21–22: they already claim P^O_refl satisfies
  Learnability and Caution-and-Symmetry and violates only Purity).

## Setting (ours)
Finite simultaneous game G ∈ RewardableZeroCounterGame m n, opponent kernels = FiniteOpponentSemimeasure
(history → Fin n → mass, total ≤ 1), prior P = countable mixture with weights, normalized discounted value,
uniform optimality at every history h with π-mass(h) > 0 and evidence(h) > 0.
H5-A (to be proved in Lean): for every ClosedClass 𝒞 and P with CoversPure_𝒞 ∧ SelfDom_𝒞, every
DetEst_𝒞 policy is ε-beaten (ε independent of δ, π) at a reachable positive-evidence history by a DetEst_𝒞
comparator. H5-B1 (corollary): an exactly optimal policy is not DetEst_𝒞.

## The question (H5-B2)
Find O (a reflective oracle), a class 𝒞_O, a prior ξ^O and a policy class Π_O such that
 (W1) 𝒞_O is a precisely defined class of DETERMINISTIC O-computable functions and satisfies C1–C5.
      Difficulty: O answers randomly at ties / non-halting mass, so "deterministic O-computable" needs a
      definition (e.g. machines all of whose queries fall outside the free region). Is it closed (C2, C5)?
 (W2) ξ^O satisfies CoversPure_(𝒞_O) and SelfDom_(𝒞_O) WITH EXACT KERNEL EQUALITY and a uniform constant.
      Known risk: LTF's completion λ̄^O_T is defined by queries about (T, x); for T' = "apply f then run T",
      queries (T', x, p) and (T, f(x), p) are different, and Def 2 leaves the free region unconstrained, so
      λ̄^O_(T')(·|x) = λ̄^O_T(·|f(x)) is NOT guaranteed (LTF only says informally that machines running
      machines are "completed in the same way"). Candidate repairs: (a) choose O consistent on wrapper
      queries (FTC15 Thm 2.3(ii) style), (b) index ξ^O by (T, wrapper list) and DEFINE the kernel as
      wrap ∘ completion (like Batch 2 evalKernel). Decide which works, and whether the repaired ξ^O is still
      a prior to which LTF Prop 20 / Thm 22 / Cor 24 apply.
 (W3) BRClosed: some policy in Π_O is EXACTLY optimal for ξ^O at every reachable positive-evidence history
      in G with our normalized discounted value (geometric δ). Check that LTF Def 19 + Cor 24 (or Thm 22
      applied to ξ^O) really give this in our finite-game/opponent-kernel encoding, including how G's
      percepts/rewards map to LTF environments and whether LTF's discount assumptions cover geometric δ.
 (W4) Π_O satisfies every policy-side hypothesis of H5-A EXCEPT DetEst: contains constant pure policies and
      𝒞_O-pure policies, closed under forceAction; and ¬DetEst_(𝒞_O) for the optimal policy (Wyeth's
      diagonal), while it is O-estimable with a randomized estimator.
 (W5) Verdict: under OUR hypotheses, is DetEst the ONLY broken assumption? If some W fails irreparably,
      say exactly which and what the true break point set is (that is itself a result).
Do not re-prove Wyeth §8's Nachbar-condition claims as new; build on them and state precisely where our
hypotheses are stronger.
"""


def prompts(ctx: Path) -> tuple[str, str, str, str]:
    b = brief(ctx)
    analyse = b + """
## TASK: write your own independent analysis. Required sections
## 0. Verdict table — rows W1–W5: HOLDS / REPAIRABLE (with repair) / FAILS / UNCLEAR, confidence %, one line.
## 1. Definitions — your precise 𝒞_O, ξ^O (index set, kernels, weights), Π_O.
## 2. Proofs or refutations for W1–W4 — full arguments; for W2 decide the completion/wrapper issue with an
   explicit argument or counterexample (a concrete machine pair and oracle behaviour if it fails).
## 3. W5 verdict and what exactly is new relative to Wyeth 2025 §8 / Nachbar 1997, 2005.
## 4. Gaps — every step you could not close, ranked by severity.
At most ~3500 words. Rigor over breadth.
"""
    attack = b + """
## ROLE: adversarial referee. Below is another mathematician's H5-B2 analysis. Break it.
Check especially: the definition of deterministic O-computability and its closure; the W2 completion/wrapper
argument (exact kernel equality, uniform constant); whether LTF Cor 24 really applies to the constructed
ξ^O and gives optimality at every reachable history in OUR value notion; mismatches with LTF/Wyeth text
(quote the full-text files); novelty claims already in Wyeth §8 / Nachbar.
Output:
## Verdict: SOUND / REPAIRABLE / WRONG
## Objections — numbered; severity (FATAL / MAJOR / MINOR), exact step, counterexample or source, repair.
## What is solid.
<<<ANALYSIS
{text}
ANALYSIS>>>
"""
    revise = b + """
## ROLE: author revising after a hostile referee report.
For every objection: FIXED (show the fix), CONCEDED (say exactly what changes), or REBUTTED (argument).
Then give the full revised analysis with the same sections (## 0 … ## 4).
<<<YOUR_ANALYSIS
{text}
YOUR_ANALYSIS>>>
<<<REFEREE
{attack}
REFEREE>>>
"""
    synth = b + """
## ROLE: synthesizer. Two independent analyses were each attacked by the other author and revised.
Write the report for the human researcher IN KOREAN (math symbols as usual). Be honest about what is
unresolved; keep [verified]/[inference] labels.
## 0. 결론 표 — W1–W5: 성립/수리 가능/실패/미정, 두 분석의 일치 여부, 확신도.
## 1. 정의 — 채택할 𝒞_O, ξ^O, Π_O (두 분석이 다르면 더 강한 쪽과 이유).
## 2. W2 (완성과 래퍼의 교환) 판정 — 핵심. 논증 또는 반례.
## 3. W5 판정 — 우리 가정 체계에서 깨지는 가정의 정확한 집합. Wyeth §8 대비 새로운 점.
## 4. H5 완료 판정에 대한 함의 — CLOSED 가능 / PARTIAL / 기준 수정 필요. 레드팀이 다시 봐야 할 단계.
## 5. 해결 안 된 반론 — 원문 요지 그대로.
## 6. 다음 행동 — 무엇을 증명/확인해야 하는지, Lean으로 옮길 부분이 있는지.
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
    return analyse, attack, revise, synth


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--step-timeout", type=int, default=2700)
    ap.add_argument("--resume")
    ap.add_argument("--b-pool", default="gemini", help="preferred pool for the B side and synthesis")
    a = ap.parse_args()
    t = a.step_timeout

    out = HERE / (a.resume or f"h5b2-{datetime.now():%Y%m%d-%H%M}")
    ctx = out / "context"
    ctx.mkdir(parents=True, exist_ok=True)
    for name, src in CONTEXT_FILES.items():
        if not (ctx / name).exists():
            shutil.copyfile(src, ctx / name)
    t4.log(f"output: {out} (context: {len(CONTEXT_FILES)} files)")
    analyse, attack, revise, synth = prompts(ctx)

    def save(name: str, text: str, who: str) -> None:
        (out / f"{name}.md").write_text(f"<!-- {name} · {who} · {datetime.now():%Y-%m-%d %H:%M} -->\n\n{text}\n",
                                        encoding="utf-8")

    def load(name: str) -> tuple[str, str] | None:
        f = out / f"{name}.md"
        if not f.is_file():
            return None
        head, body = f.read_text(encoding="utf-8").split("-->\n\n", 1)
        return None if body.startswith("(step ") else (body.rstrip("\n"), head.split("·")[1].strip())

    def step(names: list[str], jobs: list[tuple]) -> list[tuple[str, str]]:
        cached = [load(n) for n in names]
        if all(cached):
            t4.log(f"reuse {names}")
            return cached  # type: ignore[return-value]
        res = t4.pair(jobs)
        for i, (n, j, (text, pool)) in enumerate(zip(names, jobs, res)):
            if not text.startswith("(step ") and pool != j[3]:
                # a fallback pool would break the cross-attack design (e.g. claude attacking claude)
                text = f"(step {j[0]} failed: ran on {pool}, wanted {j[3]})"
                res[i] = (text, pool)  # the abort check below must see the stub
            save(n, text, pool)
        failed = [n for n, (text, _) in zip(names, res) if text.startswith("(step ")]
        if failed:  # do not feed failure stubs into later prompts; --resume reruns them
            raise SystemExit(f"step failed: {failed}")
        return res

    # agy-backed pools (gemini, agy_claude) now report only a weekly bucket; v1 budget.py
    # indexes usage["five_hour"] unconditionally. Treat a missing 5h bucket as idle (same
    # default budget.py already applies to claude), without editing the shared v1 gate.
    _read_all = t4.budget.read_all

    def _read_all_5h(*a, **k):
        pools = _read_all(*a, **k)
        for u in pools.values():
            if "error" not in u:
                u.setdefault("five_hour", {"remaining": 100.0, "resets_at": None})
        return pools
    t4.budget.read_all = _read_all_5h

    # agent_run names its log <YYYYmmdd-HHMMSS>-<role>-<pool>; two same-pool jobs started in the
    # same second shared one log and one failed (15:32:37). Space job starts by >= 2 s.
    _ask, _gate, _last = t4.ask, threading.Lock(), [0.0]

    def _ask_spaced(*j):
        with _gate:
            time.sleep(max(0.0, _last[0] + 2.0 - time.monotonic()))
            _last[0] = time.monotonic()
        return _ask(*j)
    t4.ask = _ask_spaced

    t4.budget.cmd_start_window(probe=False)
    try:
        (da, pa), (db, pb) = step(["A_analysis", "B_analysis"], [
            ("A 분석", "mathematician", analyse, "codex", t),
            ("B 분석", "mathematician", analyse, a.b_pool, t)])
        (att_a, _), (att_b, _) = step(["A_attack", "B_attack"], [
            ("A 공격", "mathematician", attack.format(text=da), a.b_pool, t),
            ("B 공격", "mathematician", attack.format(text=db), "codex", t)])
        (ra, pa), (rb, pb) = step(["A_revised", "B_revised"], [
            ("A 수정", "mathematician", revise.format(text=da, attack=att_a), "codex", t),
            ("B 수정", "mathematician", revise.format(text=db, attack=att_b), a.b_pool, t)])
        step(["synthesis"], [("종합", "planner",
                              synth.format(a=ra, att_a=att_a, b=rb, att_b=att_b, pa=pa, pb=pb), a.b_pool, t)])
        (out / "README.md").write_text("\n".join([
            f"# H5-B2 종이 세션 {out.name}", "",
            "- 먼저 읽기: [synthesis.md](synthesis.md)",
            "- A는 B 작성자가, B는 A 작성자가 공격했다.",
            *[f"  - [{n}]({n}.md)" for n in ("A_analysis", "A_attack", "A_revised",
                                              "B_analysis", "B_attack", "B_revised")]]) + "\n", encoding="utf-8")
        t4.log("done")
        return 0
    finally:
        if t4.budget.load_window():
            t4.budget.cmd_end_window()


if __name__ == "__main__":
    sys.exit(main())
