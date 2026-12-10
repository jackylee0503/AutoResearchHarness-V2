"""H5-B2 paper session, round 2: the ∃O ∀δ obligation plus a red-team pass on the round-1 synthesis.

Same pipeline as h5b2_session.py (A analysis on codex, B analysis on --b-pool, cross-attack, revise,
Korean synthesis); only the context files and the questions change.

    python3 research/got/sessions/h5b2r2_session.py [--step-timeout 2700] [--b-pool claude_code]
                                                    [--resume h5b2r2-YYYYmmdd-HHMM]
"""
from __future__ import annotations

import sys
from datetime import datetime
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import h5b2_session as base  # noqa: E402

R1 = HERE / "h5b2-20261210-1523"
base.CONTEXT_FILES.update({
    "r1_synthesis.md": R1 / "synthesis.md",
    "r1_A_revised.md": R1 / "A_revised.md",
    "r1_B_revised.md": R1 / "B_revised.md",
    "r1_A_attack.md": R1 / "A_attack.md",
    "r1_B_attack.md": R1 / "B_attack.md",
    "lean_FiniteGames.lean": base.WS / "Games/FiniteGames.lean",
})


def brief(ctx: Path) -> str:
    return f"""\
You are a research mathematician in a PAPER session, ROUND 2. The current directory is a Lean 4 repository
that is read-only for you: do NOT create or edit any file anywhere (edits are reverted). Do NOT read or touch
~/dev/experiment-workspace. Everything you need is copied in {ctx}. Answer in Markdown only. Label every
claim [verified: source + location] or [inference].

## Read first (in {ctx})
- r1_synthesis.md: round 1 result. Two independent analyses (codex, Claude), cross-attacked and revised,
  converged on: witness (O binary reflective oracle, 𝒞_O = functions computed with probability 1 by one
  probabilistic O-machine, ξ^O = code-indexed complete-then-wrap prefix dictionary (b), Π_O = RandEst_O);
  W1–W5 hold; the only broken assumption is DetEst; ¬DetEst of π* is proved directly for all δ ∈ [0,1)
  without SelfDom (A's argument). r1_A_revised.md / r1_B_revised.md / r1_*_attack.md are the sources.
- H5_COMPLETION_CRITERIA.md — read the block "B2 1라운드 후 결정" near the top: it FIXES the targets below.
- lean_FiniteGames.lean: `RewardableZeroCounterGame` (l.108), `percept a b = ⟨b, payoff a b⟩` (l.130, so the
  opponent move IS observed), `historyMass`, `finite_game_floors` (l.2780).
- lean_Task1b2.lean, lean_LSCUniversalMixture.lean, lean_Core_Computability.lean, BATCH5_H5_PAPER_PROOF.md §1,
  ltf2016_fulltext.txt, wyeth2025_fulltext.txt, lit16_H5_prior_art.md.

## Fixed decisions (do not relitigate)
- Closure fields are C1, C2, C3, C5 (no C4). Π_O = RandEst_O.
- δ-quantification: the witness must be ∃ O ∀ δ ∈ [0,1): ONE oracle O and ONE (𝒞_O, ξ^O, Π_O) that work for
  every real δ simultaneously. Note ξ^O and 𝒞_O do not depend on δ already; the issue is BRClosed — for every
  real δ some policy in the countable class Π_O must be exactly optimal at every reachable positive-evidence
  history. Round 1 only gave this for computable δ (fixed O) or ∀δ ∃O.
- "Show where Purity breaks": a proof that π* randomizes at an exact tie at SOME reachable history suffices
  (non-constructive existence accepted); a constructive witness history is a bonus, not required.

## TASK R1 (main, new): settle ∃ O ∀ δ ∈ [0,1)
Prove it or refute it. Things to consider (not exhaustive):
 - Counting: Π_O is countable, δ ranges over a continuum. Exact optimality for a non-O-computable δ must be
   achieved without the policy knowing δ. Is there an obstruction (e.g. two δ whose optimal action sets at
   some reachable history are disjoint, forcing injectivity of δ ↦ optimal policy on an uncountable set)? Or
   does optimality only depend on δ through finitely/countably many threshold comparisons, so that countably
   many policies suffice? Analyse the structure of the optimal action set A*_δ(h) as δ varies, for OUR prior
   ξ^O (which covers all 𝒞_O-pure opponents, so the posterior is rich).
 - Escape routes that keep ∃O∀δ: choose O after quantifying nothing about δ but make it strong enough
   (e.g. a reflective oracle relative to an oracle that answers comparisons of ξ^O-values as real-valued
   functions of δ, if those are uniformly O-computable in δ given δ as a REAL INPUT through queries);
   let policies in Π_O read δ? (they cannot: policies are history → action; say whether making δ a parameter
   of the game encoding is legitimate under our definitions or a cheat); a δ-independent policy optimal for
   all δ in a set.
 - If refuted: give the precise refutation and the strongest true quantified form (e.g. ∃O ∀ δ in a
   countable/co-meagre/full-measure set, or ∀δ ∃O with O ≤_T δ ⊕ O_0), with proof.
## TASK R2: red-team the round-1 synthesis (r1_synthesis.md §4 list)
 1. Lemma A and C_B law preservation (queries landing exactly on q; tree rejection sampling).
 2. Lemma B independence (fresh sample per oracle query: is this a model assumption, and is it consistent
    with LTF/Wyeth's oracle-machine semantics?).
 3. A's all-δ ¬DetEst argument, especially "σ attains V* at the reachable histories it visits" (Bellman step
    for the pure refinement σ of the selector s), and the limit E_(t+N)/E_t → 1.
 4. normalizedValue = Wyeth Γ_t-normalized value (induction to N, tail ≤ δ^N, δ = 0 separately).
 5. The prefix-scan selector is in 𝒞_O.
 6. Policy-side hypotheses checked against both the formal H5-A (DetEst comparator) and the criteria Π form.
For each: PASS / GAP (exact step, repair) / FAIL (counterexample).
"""


def prompts(ctx: Path) -> tuple[str, str, str, str]:
    b = brief(ctx)
    analyse = b + """
## TASK: write your own independent analysis. Required sections
## 0. Verdict table — R1 (∃O∀δ: PROVED / REFUTED / OPEN, with the strongest proved form), R2.1–R2.6
   (PASS / GAP / FAIL), confidence %, one line each.
## 1. R1 — full argument (proof or refutation). State the exact quantified theorem you prove.
## 2. R2 — one subsection per item 1–6.
## 3. Consequence for H5-B2 under the fixed decisions: CLOSED-able on paper / PARTIAL, and why.
## 4. Gaps — every step you could not close, ranked by severity.
At most ~3500 words. Rigor over breadth.
"""
    attack = b + """
## ROLE: adversarial referee. Below is another mathematician's round-2 analysis. Break it.
Above all attack R1: a claimed proof of ∃O∀δ (does some policy in the countable Π_O really achieve EXACT
optimality at EVERY reachable positive-evidence history for EVERY real δ, without encoding δ?) or a claimed
refutation (is the obstruction real for OUR ξ^O and OUR reachability/evidence conditions?). Then each R2 item.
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
## ROLE: synthesizer. Two independent round-2 analyses were each attacked by the other author and revised.
Write the report for the human researcher IN KOREAN (math symbols as usual). Be honest about what is
unresolved; keep [verified]/[inference] labels.
## 0. 결론 표 — R1(∃O∀δ: 증명/반증/미정, 증명된 가장 강한 형태), R2.1–R2.6(PASS/GAP/FAIL), 두 분석 일치 여부, 확신도.
## 1. R1 판정 — 채택할 논증(증명 또는 반증)과 정확한 정리 진술.
## 2. R2 판정 — 항목별. 남은 GAP은 수리 방법과 함께.
## 3. H5-B2 판정 — 고정된 결정 아래 종이로 CLOSED 가능한지, 아니면 PARTIAL인지. 근거.
## 4. 해결 안 된 반론 — 원문 요지 그대로.
## 5. 다음 행동 — 증명/확인할 것, 사용자가 결정할 것, Lean으로 옮길 부분.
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


base.brief = brief
base.prompts = prompts

if __name__ == "__main__":
    if "--resume" not in sys.argv:
        sys.argv += ["--resume", f"h5b2r2-{datetime.now():%Y%m%d-%H%M}"]
    raise SystemExit(base.main())
