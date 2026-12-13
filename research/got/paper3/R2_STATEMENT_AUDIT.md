# R2 — independent per-headline statement audit (2026-12-13)

Reviewer: a separate agent outside the proof-author chain, read-only, statements only (proofs are machine-checked).
Baseline: forced_mixing_preprint.tex v0.1 vs Lean `Library/GrainOfTruth/Games/*` at 5e743d4.

**Bottom line:** all 11 Lean statements match the theorem statements of the paper (quantifier order, inequality
directions, (1−δ)-normalization). The defects are in the surrounding prose.

## Specific checks
- (a) `min(t,1−t)−ε` (paper) = `(1−max(t,1−t))−ε` (Lean). Equal.
- (b) `ReflectiveBridge δ := ∃ π S, GloballyOptimal S δ` contains no oracle, machine or computability content; the
  docstrings (OracleConditional.lean l.24–27, 31, 175–179) over-claim. Consistent with S1_T_PAPER.md: the Prop is a
  *semantic* bridge (S1 discharges it on paper).
- (c) Lemma 3.1's N equals `detcapDepth 2 w 1 c ε L` exactly (docstring cites stale "Thm 5.1(b)").

## Per headline
| headline | verdict | correction |
|---|---|---|
| det_cap_collapse | minor | add "P a prior of measure kernels"; conclusion is "h ⊒ s, \|h\|<\|s\|+N, Ev(h)>0", not "in that region"; rename program vs cap `c` |
| forced_mixing | MATCH | intro l.117–120: add ε<t<1−ε, N = N(w,max(t,1−t),ε,L); disclose degenerate NV (fixed by NVA12) |
| moving_target | MATCH | name the target-free dominance; κ = min(t,1−t)−ε gives A1 exactly |
| kl_merge | MATCH | Lean states the post-Pinsker bound only |
| actual_play_local | minor | (L1) is not a Lean conjunct; state ν-consistent/Ev>0 domain of (L4) |
| actual_play_count | minor | it is the counting step, not "(L4) summation" |
| actual_play_tie | MATCH | disclose trivial NV (w=1, count 0) |
| actual_play_sharp | MATCH | "unbounded EXPECTED number of non-ties"; S_k ≥ ⌊(k−1)/M⌋+1 is paper-only |
| semantic_interface_consistent | MATCH | Def 6.1: replay/threshold laws are by LENGTH (all u with \|u\|<\|s\| / ≥\|s\|) |
| oracle_conditional | MATCH | part (a) loses A1's explicit depth |
| conditional_headlines | MAJOR (prose) | existential conclusion; "for that strategy" needs ∀-form + paper chain from WHLT |

## Over-claiming prose (tex line numbers, v0.1)
1. l.83–84 "All results are formalized" — Cor 3.4, Cor 4.2, Rem 4.3 paper-only.
2. l.84–85 / l.456 "cited external theorem" — chain of citations PLUS own paper derivations (l.199–200, 424–425, 433–437).
3. l.71, l.121–123 no-finite-grid — paper-only and without its hypotheses (→ COR34 batch).
4. l.77–78 "unboundedly many non-tie rounds" — expected count.
5. l.117–120 A1 summary — hypotheses and N arguments wrong.
6. l.126–127 Cor 4.2 a.s. — paper-only.
7. l.131–134 bridge described with oracle content the Lean Prop lacks.
8. l.150–153 "Every theorem in §§3–6 is a Lean declaration … with a non-vacuity instance" — false for Cor 3.4, 4.2; OLCOND NV conditional.
9. l.194 Thm 5.1 concludes (does not assume) global optimality.
10. l.233–238 Lemma 3.1 wording (see table).
11. l.381–382 sharpness shown for the expected count only, not for Cor 4.2.
12. l.481 cites Thm 11; per LEDGER §10.1 the bridge uses App C.
13. l.537–539 Lean table labels.
14. l.556–557 NV claim false for OLCOND.
15. l.566–567 understates how degenerate the A1/A2/A3 NV instances are.
