# Paper 3 continuation — final handoff (DRAFT, updated as runs land)

Baseline: `forced_mixing_preprint.tex` v0.1 (§1 Intro, §2 Model, §3 Forced mixing, §4 Ties, §5 Boundary, §6 Oracle layer,
§7 Related work, §8 Lean, §9 Open problems). Order: `CONTINUATION_ORDER.md`. Ledger: `CONTINUATION_LEDGER.md`
(row-level detail) and `tools/board_ledger.json` (status board, http://127.0.0.1:8770).

Status legend: PROVED_LEAN (gate PASS: comparator, no sorry/axioms beyond propext/choice/Quot.sound, non-vacuity file
with a theorem, paranoid replay) · CONDITIONAL (Lean proof from an explicit premise) · PAPER_PROOF · OPEN · REFUTED.

## 1. Claim ledger (compact)

| Target | Status | Lean / evidence | Premises |
|---|---|---|---|
| E1 (ε=b/2, w=1 ⇒ p=½ on support, S_k=0) | PROVED_LEAN | `Paper3.EqualityBoundary.equality_w_one` | — |
| E1+ / TILT | PROVED_LEAN | EQ1 (i),(ii) | — |
| E2 (ε=b/2, any 0<w<1 ⇒ non-ties at infinitely many depths) | PROVED_LEAN | `Paper3.ForcedEndpoint.forced_endpoint` | abstract prior witness (not a WHLT instance) |
| E+ (Ω(k/log k) non-ties at ε=b/2) | PROVED_LEAN | EPLUS | — |
| F (fair response) | PROVED_LEAN | `Paper3.FairResponse.fair_response`; FGCOR (non-tie ½, counts, a.s.) | — |
| G1 MP, two Bayesian players | PROVED_LEAN | `Paper3.MutualTwo.mutual_two`; b⁻¹ constant: G1BINV | — |
| G1 finite constant-sum games | PROVED_LEAN | G1GEN (payoff-only `PGame`); b⁻¹ constant: G1GENB; RZC class: MUTUALFIN | — |
| G2 (stopping-time energy, b⁻¹) | PROVED_LEAN | `Paper3.StoppingEnergy.stopping_energy` | — |
| G3 (lower family b²·min(k,N), w=4⁻ᴺ) | PROVED_LEAN | `Paper3.MutualLower.mutual_lower`; pinned + pointwise: `Paper3.MutualLowerPinned.mutual_lower_pinned` | — |
| Path-measure corollaries (Cor 4.2, F a.s., E1+ a.s., G1 a.s.) | PROVED_LEAN | `Paper3.PathMeasure.path_measure_corollaries`; FGCOR | Ionescu–Tulcea `trajMeasure` |
| T (moving target at same-O sampler level) | PROVED_LEAN modulo KFG | TSAMP (ε=0), TEPS (ε≥0, [ε+κ,1−ε−κ], reward-consistent hit) for EVERY sampler algebra; END-TO-END on the literal algebra: `Paper3.LiteralEndToEnd.sampler_literal_teps` (KFG → literal algebra with Optimal ∧ full TEPS conclusion ∀ε≥0) | KFG; rational δ; depth bound in TEPS has existential w (contentless as a rate) |
| S1 semantic joint existence | CONDITIONAL on KFG only | S1KFG: `KFG → ∀ δ∈[0,1), ReflectiveBridge δ` | KFG (true theorem, absent from Mathlib) |
| S2 literal bridge — MIXTURE-PRIOR VARIANT | PROVED_LEAN modulo KFG | `Paper3.LiteralBridgeFinal.literal_bridge` (LiteralS2A/B/C/E, `LiteralS2F.optimal_agent`, `LiteralS2H`); headlines end-to-end: `Paper3.LiteralEndToEnd.literal_headlines` | KFG; rational δ; prior = mixture ζ over all codes (weights 2^-(encode+1)); O non-effective |
| S2 single-component ζ = λ̄_Q (as ordered, first part) | PROVED_LEAN, no premise beyond step RO + completion | `Paper3.LiteralS2Zeta.single_component_zeta` (batch54): ∃ Q A, Q halts on positive-evidence histories, evidence(λ̄_Q) = evidence(mixture), dominance wt T·λ̄_T(h) ≤ λ̄_Q(h), A halts and is optimal under λ̄_Q | rational δ; O non-effective |
| S2 as ordered: estimability, App D | OPEN | not attempted | — |
| R1 clean replay | PASS | clean-clone build of VerifyPaper3 | — |
| R2/AUDIT2/AUDIT3 independent audits | DONE | R2_STATEMENT_AUDIT.md, AUDIT2_BATCH1.md, AUDIT3_WAVE1.md | — |
| NV: NVA12 (Thm 3.2/3.3 two-component, binding), NVA12D (δ>0), NVA3 (Thm 4.1), NVA3F (forced non-tie) | PROVED_LEAN | ForcedMixingNV, NVA12D, NVA3, NVA3F | — |
| B-a (two distinct step ROs) | PROVED_LEAN, KFG-cond. | BA | limit-computability NOT covered |
| B-L (local modification lemma) | PROVED_LEAN, KFG-cond. | BL | — |
| B1 (persistent mismatch regret) | OPEN | B_BRANCH.md §B-c.1″ | blocked on non-isolation B0-L5; generic-O route RULED OUT (§6) |

## 2. Assumptions diagram

```
KFG (Kakutani–Fan–Glicksberg; explicit premise, true, not in Mathlib)
 ├─► S2A: ∃ reflective O (machine semantics on Nat.Partrec.Code)
 ├─► S2B: ∃ step-reflective O; step ⇒ reflective
 │      └─► S2C (no premise): crossing unique, C3, bisection sampler code
 │             └─► S2E (no premise): ζ posterior-predictive sampler code
 │                    └─► S2F (no premise, ∀ step RO): optimal agent code A under literal ζ^O   [PROVED]
 │                           ├─► S2H ⇒ literal_bridge: LitBridge(δ) ∧ ReflectiveBridge(δ)      [PROVED]
 │                           └─► TLIT ⇒ sampler_literal: SamplerAlgebra + Optimal (T non-vacuous) [PROVED]
 ├─► S1KFG: ReflectiveBridge(δ) (semantic; threshold kernels need not be machines)
 ├─► BA: two distinct step ROs;  BL: local modification
 │
ReflectiveBridge(δ) ──► OLCOND (§6 headlines (a),(b) for that π)
SamplerAlgebra + Optimal/ε-optimal ──► TSAMP, TEPS (T)
Abstract priors (no oracle): Thms 3.2/3.3/4.1/5.1, E1/E2/E+, F, G1/G2/G3, path corollaries — unconditional.
```

## 3. Counterexamples / witnesses
- B1 route obstruction (red-team MAJOR-3): every S2F-template agent queries (D,x,½); by forced mixing exact ½ crossings
  occur in every subtree, so no oracle O with "no small-index rational crossings" serves the literal agent.
- E2: for every δ and 0<w<1, an abstract prior/opponent/policy with ε=b/2 and non-ties at infinitely many depths
  (so Thm 4.1's bound genuinely needs ε < b/2 OR w=1 at the boundary).
- Thm 5.1 (baseline): ε > b/2 ⇒ unbounded non-ties even at w=1.
- B-a: reflective oracles are not unique at machine level (two step ROs differing on a free coordinate).
- S1 route note: the uniform policy cannot serve as π in S1 (measure-kernel contradiction; ledger working notes).

## 4. Corrections to the baseline preprint

§1 (Introduction)
- Results/oracle bullet: "conditional on the cited reflective bridge" → the semantic bridge is PROVED in Lean from KFG
  alone (S1KFG); the literal machine-level bridge is proved through S2A–S2E, with S2F/S2H `LiteralS2F`, `LiteralS2H`, composed in `LiteralBridgeFinal.literal_bridge`.
- Verification paragraph: "the reflective bridge … is not proved in Lean" → replace by the KFG-premise statement.
- Add the new results: equality boundary ε=(1−δ)/2 resolved (E1/E2/E+), fair response (F), mutual learning in
  finite constant-sum games (G1, constant 2(b²+b⁻¹)), lower family (G3), improved patience constant (G2).
§4 (Ties)
- Cor 4.2 "on paper only" → PROVED_LEAN (PathMeasure, Ionescu–Tulcea path measure).
- Thm 4.1's constant `(1−δ)^{-2}` improves to `(1−δ)^{-1}` via the stopping-time energy bound (G2); state both.
§5 (Boundary)
- "the case ε=(1−δ)/2 is open" → resolved: at w=1 no non-ties (E1); for every 0<w<1 infinitely many may occur (E2);
  rate Ω(k/log k) (E+). Sharpness among same-oracle strategies remains OPEN.
§6 (Oracle layer)
- Rename `ReflectiveBridge` → *semantic bridge* (AUDIT3: it is semantic; the literal bridge is `LitBridge`).
- Citation chain (i)–(iv) is superseded: (i) S2A/S2B, (ii) S2C (sampling, incl. ties), (iii) we use the completed
  MIXTURE over all codes, each component a measure (completion), with exact Bayes conditionals sampled by rejection
  (S2E) — this sidesteps the footnote-9 ratio issue instead of passing to the single-component ζ; (iv) S2F.
- Thm 6.3 needs `0<δ`; S1KFG/S2H cover `0≤δ<1` (S2H rational δ).
§7 (Related work): add F/G1 vs Kalai–Lehrer merging and Noguchi (rates, mutual dominance, finite games); B-a vs
  WHLT App C non-uniqueness.
§8 (Lean): table gains the Paper3.* declarations (see §5 below); "NV instances do not yet exhibit binding at w<1 on
  both components" → done (NVA12, NVA12D with δ>0; NVA3/NVA3F for Thm 4.1); Cor 3.4 is Lean (NoFiniteGrid).
§9 (Open problems)
- Bullet 1 (ε=(1−δ)/2): resolved (see §5).
- Bullet 2 (oracle randomization → fair coins on ties): resolved as a count bound, E Σ (ν(1|H)−½)² ≤ (1+b⁻³)ln(1/w) (G2 (iii)).
- Bullet 3 (other zero-sum games, constants, lower family): resolved (G1GEN/G1GENB, G3).
- Bullet 4 (unconditional Lean bridge): reduced to KFG (S1, S2).
- Release gates: clean-clone build and independent statement audits are DONE (R1, R2, AUDIT2, AUDIT3).

## 5. Declarations and build logs
- Main Lean commit: experiment-workspace `a459ac4` (59 decls; log `checks/verify59.log`); clean replay below was at `e3b4a56` (Lean 4.36.0, Mathlib fc4f59e5). Entry point `lean_proj/VerifyPaper3.lean`:
  56 `#print axioms`, every one `[propext, Classical.choice, Quot.sound]`, no `sorryAx` (log: `checks/verify56.log`, reproduced
  in the clean-clone replay below).
- New modules (namespace `Paper3.*`): FgCorollaries.fg_corollaries, MutualGeneral.mutual_general,
  MutualGeneralBinv.mutual_general_binv, MutualTwoBinv.mutual_two_binv, LiteralS2B.step_reflective_exists,
  LiteralS2C.completion_sampler, LiteralS2E.mixture_sampler, LiteralS2F.optimal_agent, LiteralS2H.literal_bridge_of_agent,
  SamplerTargetEps.sampler_moving_target_eps, SamplerLiteral.sampler_literal_of_agent, TieForcedNV.tie_forced_nonvacuity,
  ForcedMixingNVDiscount.two_component_nonvacuity_discount, MutualLowerPinned.mutual_lower_pinned,
  OracleNonUnique.two_distinct_oracles, OracleLocalMod.local_modification, LiteralBridgeFinal.{literal_bridge,
  sampler_literal, s2f_for_s2h, s2f_for_tlit}; earlier waves: see CONTINUATION_LEDGER (36 decls at 7a8943c).
- Clean-clone replay: PASS — fresh `git clone` of experiment-workspace at `e3b4a56` (Mathlib packages reused via `cp -c`),
  `lake build` of every VerifyPaper3 import (6425 jobs, all Library modules rebuilt), `lake env lean VerifyPaper3.lean`:
  56 declarations, all `[propext, Classical.choice, Quot.sound]`, no sorry (2026-12-13, 1m34s). Logs: `checks/cleanreplay_{build,verify,time}.log`.
- `4151aa5` adds `LiteralEndToEndT.sampler_literal_teps` and `LiteralEndToEndHeadlines.literal_headlines`
  (red-team compositions; the T and headline statements now hold on ONE literal instance).
- `57953b6`: red-team upgrades — `OracleConditional.oracle_conditional_nonneg` and
  `LiteralEndToEnd.literal_headlines_nonneg` (headlines at 0≤δ), `LiteralEndToEnd.sampler_literal_tsamp` (ε=0 set
  equality for the literal agent, KFG), `EqualityBoundaryNV.equality_w_one_nonvacuity` (Lean NV for E1),
  `ForcedEndpointMono.forced_endpoint_mono` (Table 1 cell ε≥b/2, w<1). The 7 knife-edge declarations moved to
  `VerifyKnifeEdge.lean`. `VerifyPaper3.lean`: 57 declarations; `VerifyKnifeEdge.lean`: 7; all standard axioms.
- `d427735` (FINAL Lean state): `forced_endpoint_mono` keeps full support of π and non-unit dominance (AUDIT4 caveat). Clean-clone replay #4: PASS at `d427735` (6439 jobs, 96 s; logs `checks/cleanreplay_d427735_*.log`).
- Clean-clone replay #3: PASS at `57953b6` (6439 jobs, 174 s; Mathlib packages reused, project modules rebuilt). Logs:
  `checks/cleanreplay_57953b6_*.log`.
- Clean-clone replay #2: PASS at `a459ac4` (59 decls, 6431 jobs, 96 s, all standard axioms, no sorry). Logs:
  `checks/cleanreplay_a459ac4_{build,verify,time}.log`.
- Every result passed the harness gate (comparator against the locked statement, no sorry/new axioms, standard
  axioms, non-vacuity file with a `theorem`, paranoid re-check, deterministic replay `matches_final_state: true`).

## 6. Next unresolved mathematical obstruction
B1 (persistent regret under oracle mismatch) is blocked on non-isolation (B0-L5): constructing step ROs `O_n → O`
(metric of B0 §2) with `O_n ≠ O`. B-a/B-L give distinct oracles but modify small-index coordinates (machines that sample
all codes statically query every pinned machine), and crossing points at small-index rationals are exact ties a nearby
oracle must preserve. The previously proposed route — a generic `O` with no small-index rational crossings — is RULED OUT
(Fable red-team MAJOR-3): the S2F agent queries (D,x,½), and forced mixing produces exact ½ crossings in every subtree,
so the ties at ½ are structural. Any perturbation `O_n → O` must preserve these exact ties. Remaining candidate:
perturb only coordinates of machines outside the agent's query closure, with a quantitative `2^{-n}` influence bound
and a selection theorem for the pinned fixed point that keeps every ½-tie. See `B_BRANCH.md` §B-c.1″.

## 6b. Red-team (Fable, high) — known caveats kept in the paper
Full report: `REDTEAM_FABLE_HIGH.md`. No false, vacuous or nonstandard-axiom theorem. Caveats:
- NVA12D still degenerate (fair predictive, every policy optimal).
- TEPS/TSAMP depth bound: w existential ⇒ no rate content.
- LitBridge does not assert that threshold machines halt (literal_headlines does assert A halts).
- G1 finite games: rational payoffs; a.s. results only for MP; no exceedance counts for `PGame`.
- B-a "the mixtures differ" claim is a non sequitur; only "two distinct step ROs" is claimed.
- Order items not addressed: E1/E2/Thm 4.1/Thm 5.1 truth table, G1-lemma reuse note, prior-work audit extension.

## 7. Submission readiness vs progress
**Progress (continuation order).** Closed in Lean: E1 (with Lean NV), E2 (and every ε≥b/2), E+, F, G1 (MP and finite
constant-sum, caveats), G2, G3, T (sampler level; end-to-end on the literal instance for both TSAMP conclusions at
ε=0 and TEPS ε≥0, KFG), S1 (KFG), S2 mixture-prior variant (KFG, rational 0≤δ<1) and S2 single-component ζ, R1
(clean-clone replays, final at `d427735`), R2 + AUDIT4 statement audits. B-a, B-L proved.
OPEN: S2 as ordered beyond the single-component part (estimability, App D); B1 (next obstruction §6).
Final Lean state `d427735`: `VerifyPaper3.lean` 57 declarations, `VerifyKnifeEdge.lean` 7, standard axioms only.

**Submission readiness (paper `paper3_v0_2.tex`, 27 pp., builds clean).**
- Fable-high red-team on the ledger (REDTEAM_FABLE_HIGH.md): all MAJOR items acted on.
- Opus red-team on the paper (REDTEAM_OPUS_V02.md, 0 BLOCKER / 4 MAJOR / 13 MINOR / 11 NIT): ALL items applied;
  three [P] steps upgraded to Lean (δ=0 headlines, TSAMP set equality for the literal agent, E1 NV, Table 1 cell).
- Independent statement audit of the 8 late declarations (AUDIT4_LATE_DECLS.md): none misstated or vacuous; the one
  dropped-conjunct caveat fixed in Lean (`d427735`).
- Prior-work audit extended to v0.2 (PRIOR_WORK_AUDIT_V02.md): no result KNOWN; Thm 4.4, Prop 5.3, Thm 7.1 PARTIALLY
  KNOWN; Thm 4.1 count-bound novelty DOWNGRADED (Fudenberg–Levine 1992, Gossner 2011); paper updated accordingly.
- Verdict: ready as an arXiv preprint. Residual risks: Gossner–Tomala 2008 and Jordan 1993 not read in full;
  two bibliographic details unverified and omitted; notation `t` (threshold/target) overloaded. Journal submission
  would still benefit from condensing §6 (oracle layer) relative to §3.
