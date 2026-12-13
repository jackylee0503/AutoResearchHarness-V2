# Paper 3 continuation — claim ledger

Order: [CONTINUATION_ORDER.md](CONTINUATION_ORDER.md) (adopted 2026-12-13). Baseline: forced_mixing_preprint v0.1.
Statuses: PROVED_LEAN, PAPER_PROOF, CONDITIONAL, REFUTED, OPEN, BLOCKED. A weaker theorem leaves its parent OPEN.

## 0. Baseline pin (scheduler contract)

| item | value |
|---|---|
| Lean workspace | `~/dev/experiment-workspace/lean_proj` (git root = `experiment-workspace`) |
| baseline commit named by v0.1 | `009eff1` — **not reproducible from a clean checkout** (see R1) |
| repaired baseline commit | `5e743d4` (tracks `MetaGoTRegress.lean` + `Library/got-batch16..25`) |
| toolchain | `leanprover/lean4:v4.36.0` (Lean 4.36.0, commit 611c117b) |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| other deps | plausible 054b228c, LeanSearchClient 4fb58e74, importGraph 8370c640, proofwidgets 2f0f3520, aesop 66ff77cf, Qq ff055a2f, batteries b4b25a38, Cli 50810f72 |
| verification entry | `lean_proj/VerifyPaper3.lean` (36 `#print axioms` at 7a8943c, all `[propext, Classical.choice, Quot.sound]`; KFG / sampler premises are hypotheses inside statements) |
| time indexing | round index = `h.length` (history of completed rounds, oldest first); root `[]` = round 0; `pathSum f k []` sums `f` over depths `0..k-1` |
| evidence | `G.evidence P h = Σ' i, P.weight i * G.historyMass (P.kernel i) h`; `historyMass` = product of column move masses, 0 on reward-inconsistent percepts |
| value | `normalizedValue = (1-δ) * ⨆ k, finiteValue k` with posterior predictive `predictReal = nextMass/evidence` |

### §8 declarations (exact Lean statements — printed 2026-12-13)
- `ActualPlayTie.A3TieStatement` (Thm 4.1): ∀ Index P ν π w δ ε, IsMeasureKernel ν → (∀ i, IsMeasureKernel (P.kernel i)) → DominatesKernelGame MP P ν w → ThresholdHalf π ν → 0 ≤ δ → δ < 1 → ε < (1-δ)/2 → EpsOptimalOnPathGame MP P δ ε π → ∀ k, pathSum MP ν π (NT.indicator 1) k [] ≤ log(1/w)((1-δ)²+(1-δ)⁻²)/((1-δ)/2-ε)².
- `ForcedMixing.A1ForceStatement` (Thm 3.2): global ε-optimality, valid prefix `s` for `hardcodeOpp s (thresholdOpp π t)`, tie-free dominance `w ≤ evidence P u` on the region of depth ≤ |s|+N ⇒ ∃ h ⊒ s, |h| < |s|+N, π(1|h) = t.
- `MovingTarget.A2TargetStatement` (Thm 3.3): same with `t : History → ℝ`, `t u ∈ [ε+κ, 1-ε-κ]`, `δ^L ≤ κ/4`.
- `OracleLayer.ThresholdSemantics π` (Def 6.1) — structure with fields ζ, ζ_measure, thr, thr_measure, thr_replay, thr_below, thr_above, wt, wt_pos, dom (all fields are HYPOTHESES when used).
- `OracleLayer.semantic_interface_consistent` (Prop 6.2): ∀ π, Nonempty (ThresholdSemantics π).
- `OracleConditional.oracle_conditional` (Thm 6.3) and `conditional_headlines` (`ReflectiveBridge δ ⇒ …`); `ReflectiveBridge δ := ∃ π S, GloballyOptimal S δ` — a Prop PARAMETER, not an axiom.
- `ActualPlaySharp.A3SharpStatement` (Thm 5.1).

Assumption kinds: no custom `axiom` anywhere (all 18 declarations: `[propext, Classical.choice, Quot.sound]`).
External content enters only as (i) hypotheses of the theorem statements, (ii) fields of `ThresholdSemantics`,
(iii) the Prop `ReflectiveBridge δ` passed as an argument. No typeclass carries mathematical content.

## 1. Claim ledger

| ID | claim | status | evidence | next |
|---|---|---|---|---|
| R1 | clean-clone build of VerifyPaper3 | **PASS at 5e743d4** (FAILED at 009eff1: `MetaGoTRegress.olean` missing, file untracked) | `checks/R_clean_build.log` | commit pin into paper |
| ENERGY | f ≤ b d + D ⇒ E Σ f² ≤ 2B(b²+b⁻²) | **PROVED_LEAN** (got-batch26, gate PASS all checks) | — | promote |
| E1 | ε=b/2, w=1 ⇒ p=½ at every jointly supported history; S_k = 0 | **PROVED_LEAN** (got-batch26 EQ1 iii) | `Paper3.EqualityBoundary.equality_w_one` | — |
| E1+ | ε=b/2, any w ⇒ E Σ (p−½)² ≤ (1+b⁻⁴) ln(1/w) (new) | **PROVED_LEAN** (EQ1 ii) | same decl | a.s. form in PATHAS (d) |
| TILT | ∀ε: E Σ_{NT} [b(½+|p−½|)−ε]_+² ≤ (b²+b⁻²) ln(1/w) | **PROVED_LEAN** (EQ1 i) | same decl | — |
| E2 | ε=b/2, any 0<w<1: infinitely many non-ties on every path, S_{e_j+1}=j+1 | **PROVED_LEAN** (got-batch26 EQ2) | `Paper3.ForcedEndpoint.forced_endpoint`; numeric check `checks/check_e2_endpoint.py` | E+ (EPLUS, got-batch31) |
| F | ∀ε: E Σ [b z_r − ε]_+² ≤ (b²+b⁻²) ln(1/w); ε=0: E Σ (r−½)² ≤ (1+b⁻⁴) ln(1/w) | **PROVED_LEAN** (got-batch26 FAIR, gate PASS) | — | a.s. corollary via `Kernel.traj` |
| G1-bin | two players, MP: E Σ [b g − ε₁−ε₂]_+² ≤ 2(b²+b⁻²) ln(1/(w₁w₂)) | **PROVED_LEAN** (got-batch27 MUTUAL2) | `Paper3.MutualTwo.mutual_two` | finite games |
| G3 | lower family b² min(k,N), w=4⁻ᴺ, global exact optimality ∀δ | **PROVED_LEAN** (got-batch27 LOWER) | `Paper3.MutualLower.mutual_lower` | — |
| KLMERGEN | finite Pinsker + merging for n columns | **PROVED_LEAN** (got-batch29) | `GrainOfTruth.Games.MergeN.kl_merge_n` | feeds G1-fin, G2 |
| G1-fin | finite constant-sum games (security certificates at the same v, mutual dominance) | **PROVED_LEAN for the library class `RewardableZeroCounterGame`** (rational payoffs + zero-counter column per row + rewardability gap; fields unused by the proof) — got-batch34 MUTUALFIN. General finite constant-sum games: **PROVED_LEAN** (got-batch39 G1GEN, gate PASS; payoff-only `Paper3.General.PGame`) | `Paper3.MutualFinite.mutual_finite` (pending merge) | G1GEN; a.s./counts → FGCOR |
| G2 | E Σ D² ≤ ln(1/w)/(2b); F with (b²+b⁻¹), ε=0 (1+b⁻³) | **PROVED_LEAN** (got-batch32 GTWO) | `Paper3.StoppingEnergy.stopping_energy` | G1 with b⁻¹ constant not yet |
| E+ | Ω(k/log k) non-tie count at ε=b/2, any 0<w<1; δ=0: count = k | **PROVED_LEAN** (got-batch31 EPLUS; manual verify-root PASS + in-run PASS after NV fix) | attempt pending merge | no converse claimed |
| T | same-O sampler moving target | **T (order-level) OPEN.** Proved: PAPER_PROOF (ε=0) + PROVED_LEAN conditional on the sampler-algebra closure laws; AUDIT3: (a) no Lean witness that a `SamplerAlgebra` with `Optimal S δ` exists (possibly vacuous until S2), (b) ε=0 only (order: targets in [ε+κ,1−ε−κ]), (c) hit history not stated reward-consistent, (d) dominance assumed via `dom`/`colKernel`. Details: (TSAMP: moving target + set equality {p(h)}∩(0,1) = S_O; TSAMPNV: the interface is inhabited for every π) — got-batch32, verify-root PASS | attempts in lean_clones/pending | merge |
| S1 | semantic joint existence | **PAPER_PROOF + PROVED_LEAN conditional on KFG only** (got-batch33 S1KFG, gate PASS by manual verify-root after NV-file fix): `KFG → ∀ δ ∈ [0,1), ReflectiveBridge δ`; proof applies KFG to the cube with the box correspondence, fixed point ⇒ greedy ⇒ globally optimal. Unconditional Lean BLOCKED only on KFG absent from Mathlib. | attempt `lean_clones/pending/attempts/S1KFG.lean` | merge |
| S2 | literal oracle bridge | PARTIAL — mixture-prior variant PROVED_LEAN modulo KFG (literal_bridge, literal_headlines); single-component ζ = λ̄_Q PROVED_LEAN (S2ZETA, batch54, Paper3.LiteralS2Zeta.single_component_zeta); estimability and App D OPEN. Red-team MAJOR-1. | KFG | S2ZETA → estimability → App D |
| R2 | per-headline independent audit | **DONE for baseline 11 headlines**: all statements MATCH; 15 prose over-claims | R2_STATEMENT_AUDIT.md | re-audit new headlines before release |
| NVA3 | Thm 4.1 NV: ∀δ, two components, 0<w<1 binding, positive count | **PROVED_LEAN** (got-batch31 NVA3, manual verify PASS) | pending merge | — |
| R3 | two-component NV for 3.2/3.3 | **PROVED_LEAN** (got-batch28 NVA12, binding at non-root history, 0<w<1) | `ForcedMixingNV.two_component_nonvacuity` | A3 analogue NVA3 (got-batch31) |
| R4 | Cor 3.4 in Lean | **PROVED_LEAN** (got-batch28 COR34) | `NoFiniteGrid.no_finite_grid` | — |
| Cor 4.2 | a.s. eventual ties (+ F a.s., E1+ a.s.) | **PROVED_LEAN** (got-batch31 PATHAS, Ionescu-Tulcea `Kernel.trajMeasure`) | `Paper3.PathMeasure.path_measure_corollaries` | G1 a.s. → FGCOR |
| B | oracle mismatch branch | OPEN | B0_CONTRACT.md v0.1 | freeze templates |

## 2. Working notes

### R3 two-component NV for Thm 3.2 (hand construction, to be formalized)
`w = 1/2`, `P = ½K₁ + ½K₂`, `K₁` = column 0 at round 0 then fair, `K₂` = column 1 at round 0 then fair; predictive is
fair at every positive-evidence history (root: ½/½; afterwards the surviving component is fair). Hence EVERY policy
is globally exactly optimal (ε = 0), any δ. Take `π ≡ t` and `s = [(a, ⟨0, u(a,0)⟩)]`: `K₁` replays `s`, so `C_t^s`
is dominated on the tie-free region `{s}` with `evidence(s) = ½ = w` — binding at the tested history `s`.
Conclusion `h = s`. A richer variant ties one round later (non-tie at `s`, fair predictive at `s` via equal
posterior weights). Global optimality is NOT an obstruction here because the predictive is fair everywhere.

### Open caveat from R2
A3 (Thm 4.1) NonVacuity is trivial (w=1, zero count). A w<1 instance with a genuinely positive count below the
boundary is still owed (EQ2 is AT the boundary).

## AUDIT2 (independent, outside proof chain) — Batch 1 headlines, 2026-12-13
Report: AUDIT2_BATCH1.md. No MAJOR statement defects in the 9 new headlines. Gaps vs the order (parents stay OPEN until closed):
- F: no Lean a.s. statement (→ PATHAS, got-batch31); old non-tie count recovery (z = 1/2 on non-ties) not stated (→ FGCOR, queued).
- G1: MP only (→ MUTUALFIN retry got-batch34); ε_i = 0 a.s. g → 0 and expected gap-exceedance counts not stated (→ FGCOR, queued);
  column game `G₂` assumed, never instantiated (one-line instance, → FGCOR).
- G3: best dominance constants shown only as upper bounds at some history, not pinned to the last scripted prefix (minor).
- R3/NVA12: instance uses δ = 0 where every policy is optimal, so π hits t by construction, not by force — report as
  "non-vacuity of hypotheses with binding dominance", NOT as "global optimality forces mixing in a non-trivial instance".
  A δ > 0 instance where optimality is non-trivial is OPEN (possible obstruction: global optimality under a 2-component prior
  with binding dominance tends to make the predictive fair; record if confirmed).

## S2 progress
- S2A (got-batch35): machine semantics on `Nat.Partrec.Code` + `KFG → ∃ reflective oracle` — **PROVED_LEAN conditional on KFG** (manual verify-root PASS).
- S2B (step oracles, D3 form) and S2C (completion uniqueness, C3, bisection sampler as a Partrec program): running got-batch36.
- G1GEN (G1 for general finite constant-sum games, payoff-only structure): running got-batch37.

## Infra note (2026-12-13)
Six correct proofs were gated FAIL repeatedly because the NonVacuity files I wrote contained only `example` blocks; the gate's
NV check requires a `theorem` declaration. Comparator/paranoid/axioms were PASS on every such attempt. Fixed by editing NV
(example → theorem), `gate lock --replace`, and manual `gate verify-root` of the saved attempts.

## Wave 1 merged (2026-12-13, experiment-workspace 7a8943c)
PathMeasure, StoppingEnergy, EndpointRate, SamplerTarget, SamplerInterface, TieNonVacuity, SemanticBridge, LiteralS2A, MutualFinite. Gate Library lock refreshed; clones q2/q3/q4 synced. Running: got-batch38 (S2B, S2C), got-batch39 (G1GEN), got-batch40 (FGCOR). Independent audit AUDIT3 of the nine new headlines running.

## AUDIT3 (independent, statement-level) — wave 1 headlines, 2026-12-13
Report: AUDIT3_WAVE1.md. No MAJOR findings. Carry-forward caveats:
1. T may be vacuous in Lean (no `SamplerAlgebra` with `Optimal` exhibited; S1 gives `ThresholdSemantics`, not `SamplerAlgebra`) — only S2 closes it.
2. T weaker than ordered: ε=0 only; hit history not reward-consistent; dominance assumed.
3. G1-fin class far narrower than finite constant-sum [0,1] games (rational, zero-in-row, one-in-column, gaps) → G1GEN.
4. G2 is single-player MP only; "b⁻¹ in G1" not stated → G2 parent stays PROVED only for MP; G1-b⁻¹ OPEN.
5. Naming: `ReflectiveBridge` is semantic — rename to `SemanticBridge` in paper; `SamplerAlgebra`/`KFG` duplicated unlinked copies (consolidate at packaging).
6. Tie NV example degenerate (all policies optimal) — needs a non-degenerate instance (open minor item).

## Wave 2/3 (2026-12-13)
- FGCOR SOLVED (got-batch40): F non-tie |ν−½|=½, MP exceedance + a.s. g→0, finite-game exceedance, ∃ G₂ instance. Closes AUDIT2 gaps on F/G1 a.s./counts and G₂ instantiation.
- G1GEN SOLVED (got-batch39): G1 for payoff-only finite constant-sum games.
- S2B SOLVED (got-batch38). S2C running.
- Launched: G1BINV (batch41, q2: G1 with 2(b²+b⁻¹)), TEPS (batch42, q4: T with ε>0 + reward-consistent hit). Written: S2E (queued after S2C).
- Merge of FGCOR/G1GEN/S2B into main lean_proj deferred until no run is live (global Library relock).
- S2C SOLVED (got-batch38). G1BINV SOLVED (got-batch41): G1-bin with 2(b²+b⁻¹) ⇒ "b⁻¹ in G1" PROVED for MP. TEPS SOLVED (got-batch42): T with ε ≥ 0, targets in [ε+κ,1−ε−κ], reward-consistent hit (conditional on sampler algebra). 
- Launched: S2F (batch44, q2: literal optimal agent, WHLT Thm 18), G1GENB (batch45, q4: finite-game b⁻¹).
- Pending merge into main lean_proj (needs all runs idle): FGCOR, G1GEN, S2B, S2C, G1BINV, TEPS (attempts in lean_clones/pending/attempts).

## Merge 2 (2026-12-13, experiment-workspace e3b4a56)
- Packaged 16 results (FGCOR, G1GEN, G1GENB, G1BINV, S2B, S2C, S2E, S2F, S2H, TEPS, TLIT, NVA3F, NVA12D, G3P, BA, BL) as `Paper3.*` modules,
  plus `Paper3.LiteralBridgeFinal` composing S2F with S2H and TLIT (statement copies are definitionally equal; `exact`).
- VerifyPaper3: 56 `#print axioms`, all `[propext, Classical.choice, Quot.sound]`, no sorryAx. Gate Library relocked; clones synced.
- S2 mixture-prior VARIANT closed modulo KFG (as ordered: OPEN, see row S2): `literal_bridge : KFG → ∀ δ:ℚ ∈ [0,1), LitBridge δ ∧ ReflectiveBridge δ`.
- T CLOSED modulo KFG: TEPS/TSAMP hold for every sampler algebra, and `sampler_literal` exhibits the literal one with optimality.
- Infra: Codex→Claude fallback pools (pools.got-cc-codex.json, backup .bak-20261213); batches 51–53 resumed under it
  without preflight (harness repo had research-doc-only commits since init; recorded harness_sha in later calls differs).
