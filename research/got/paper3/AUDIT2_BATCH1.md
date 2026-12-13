# AUDIT2 — independent statement audit, continuation Batch 1 + R items (2026-12-13)

Reviewer: separate agent outside the proof-author chain, read-only, statements only (proofs are machine-checked
and were not re-checked). Lean: `lean_proj/Library/GrainOfTruth/Games/*` as of branch HEAD 239d35c.
Reference texts: CONTINUATION_ORDER.md (targets E1, E2, F, G1, G3, R), CONTINUATION_LEDGER.md §1 claims.

**Bottom line:** no MAJOR finding. All 9 headline Props say what their ledger claims say: quantifier order,
inequality directions, constants, `(1−δ)` normalization, natural log, and row/column transport are correct.
None of the hypotheses can make a conclusion vacuous by `toReal ⊤ = 0` or `log(1/0)`, because dominance at
the root forces `0 < w ≤ 1`. All findings are minor. Most are parts of the order's targets that are not
Lean conjuncts (a.s. corollaries, the finite-game G1, exceedance counts). Under the order's rule, those
parent items stay OPEN and must not be reported as done.

## Definitions checked
- `pathSum f (k+1) h = f h + Σ_a Σ_b π(a|h).toReal · ν(b|h).toReal · pathSum f k (h ++ [(a, percept a b)])`,
  with `pathSum f 0 = 0`. So `pathSum f k []` = E_{π×ν} Σ_{t<k} f(H_t), over depths 0..k−1, with independent
  stage draws. Item 1 is confirmed.
- `DominatesKernelGame G P ν w := 0 < w ∧ ∀ h, w · historyMass ν h ≤ evidence P h`. This is cumulative
  prefix-law dominance on every history, and `historyMass` is 0 on reward-inconsistent percepts.
- `EpsOptimalOnPathGame`: for all ρ (any history-dependent policy), at every h with `0 < π.historyMass h` and
  `0 < evidence P h`. This is on-path in the row's own actions, under the player's own prior.
- `ThresholdHalf π ν` constrains ν only at strict non-ties of π. At ties ν is free. This matches C_{1/2}.
- `percept a b = ⟨b, payoff a b⟩`, which comes from payoff, so a hypothesised `G₂` is pinned by its payoff up
  to irrelevant fields. `toP2Gen` and `fromP2Gen` both map `(x, (y, r)) ↦ (y, (x, 1−r))`.

## Per headline
| headline | claim | verdict | issue / note |
|---|---|---|---|
| `Paper3.EnergyBound.energy_bound` | ENERGY | MATCH | "supported histories" = a set `Good` closed under positive-weight children, `h₀ ∈ Good`. `d` is not required ≥ 0 (a harmless generalization). RHS `2 * B * ((1 - δ) ^ 2 + 1 / (1 - δ) ^ 2)` matches. |
| `Paper3.FairResponse.fair_response` | F | MATCH (minor) | (i) `max 0 ((1 - δ) * \|(ν.moveMass h 1).toReal - 1 / 2\| - ε)` squared, bound `((1-δ)^2 + 1/(1-δ)^2) * log(1/w.toReal)`. (ii) `(1 + 1/(1-δ)^4) log(1/w)`. Both are exact. `ε` is quantified over all of ℝ, not only ε ≥ 0; for ε < 0 the statement is vacuous (see below), which is harmless. `ThresholdHalf π ν` is assumed, which is correct: it is one of Thm 4.1's hypotheses and the order says "under Theorem 4.1's … hypotheses". |
| `Paper3.EqualityBoundary.equality_w_one` (i) | TILT | MATCH | The indicator of `(π h 1).toReal ≠ 1/2` times `[b(½+\|p−½\|) − ε]_+²` matches the claim, for every ε. |
| same, (ii) | E1+ | MATCH | `ε = (1 - δ) / 2 → … ((π h 1).toReal - 1/2)^2 … ≤ (1 + 1/(1-δ)^4) log(1/w)`. Sums over all rounds; ties contribute 0. |
| same, (iii) | E1 | MATCH | `ε = (1-δ)/2 → w = 1 → (∀ h, 0 < π.historyMass h → 0 < historyMass ν h → (π h 1).toReal = 1/2) ∧ count = 0`. "Jointly supported" is exactly π-reachable and ν-consistent. There is no Lean non-vacuity instance; the trivial one is P = δ_ν, π ≡ ½ (paper-level). |
| `Paper3.ForcedEndpoint.forced_endpoint` | E2 | MATCH | Every ingredient of the order is present: full-support μ (`0 < μ.moveMass h b`) and full-support π (`0 < π h a`); both are measure kernels; `ThresholdHalf π ν`; dominance `ofReal w` for the given `0<w<1`; best constant < 1 (`∃ h, historyMass ν h = 1 ∧ evidence (δ_μ) h < 1`); GLOBAL b/2-optimality (every positive-evidence h, every ρ). Non-ties are at infinitely many depths n where EVERY history of length n is a non-tie, which is stronger than "every path". `∃ e StrictMono, S_{e j + 1} = j+1`. Minor: `e` is existential rather than the explicit `n_j`. |
| `Paper3.MutualTwo.mutual_two` | G1-bin | MATCH (minor) | The sum is over actual joint play `π₁ × p1AsOppGen π₂` in row coordinates. The column's kernel read at row history h is `π₂ (fromP2Gen h)`, and the column-coordinate reward is `1 − u`, which equals `G₂`'s percept reward because `G₂.payoff b a = 1 - u a b`. ε₂ is on-path optimality of π₂ under P₂ in `G₂`, in its own coordinates, and dominance w₂ is over `p1AsOppGen π₁` in `G₂`. Item 2 is confirmed. The gap `saddleGap2` is max_a u(a,q) − min_c u(p,c). The RHS `2 * (b^2 + b⁻²) * log (1/(w₁.toReal * w₂.toReal))` is exact. Minor: the result holds for matching pennies only (labelled "bin", so G1 stays OPEN). Inhabitation of `G₂` is not shown in Lean (see vacuity). |
| `Paper3.MutualLower.mutual_lower` | G3 | MATCH (minor) | Existential for every δ ∈ [0,1) and N ≥ 1. It includes measure-kernel priors (index `Fin 2`), mutual dominance `(4)⁻¹ ^ N`, GLOBAL EXACT optimality for both players in their own games (`… ≤ normalizedValue P π δ h`, no ε), and `pathSum ((1-δ) g)^2 = (1-δ)^2 * min k N`. Item 3 is confirmed. Minor: (a) the best-constant witnesses are `∃ h` with ν-mass 1 and evidence `w + (1−w)4^{-N}` and `w + (1−w)(3/4)^N`, but h is not pinned to the last scripted prefix (`h.length = N`). This still gives an upper bound on the best constant, which is what rules out a tiny certificate. (b) The Prop does not state "g = 1 for t < N, then 0" pointwise. That follows only from the sum identity for all k together with 0 ≤ g ≤ 1. (c) The mixture structure (truth weight w, base 1−w, the 1/4 and 3/4 bases) lives only in the proof, not in the Prop. |
| `GrainOfTruth.Games.MergeN.kl_merge_n` | KLMERGEN | MATCH | Pinsker `(½Σ\|p−q\|)² ≤ Σ p log(p/q) / 2` with supp p ⊆ supp q. The `0·log 0 = 0` convention holds because `Real.log 0 = 0`. Generic m, n with `[NeZero]`. The conditional and root forms are the same as `kl_merge`. |
| `GrainOfTruth.Games.NoFiniteGrid.no_finite_grid` | Cor 3.4 | MATCH (minor) | Matches tex l.283–289: one global ε-optimality, and for every rational t ∈ (ε,1−ε) a valid prefix plus `∃ w L` satisfying Thm 3.2's hypotheses. Conclusions: every such rational is hit in the subtree of s, and if ε < ½ the output set is `¬ Set.Finite`. "Every subtree" follows from ∀ s. Minor: there is no Lean witness that the hypotheses can hold for ALL rational t at once; that needs a prior dominating every hard-coded threshold program, i.e. the conditional bridge. |
| `GrainOfTruth.Games.ForcedMixingNV.two_component_nonvacuity` | R3 | MATCH (minor) | It meets the order literally: both weights are in (0,1) and the kernels are distinct (column 0 vs column 1 at the root). `0<w=½<1`. ε = 0. Global optimality holds. The root is a non-tie. `evidence P u = w` at a non-root u in the tested region. Minor: the witness uses δ = 0, L = 1, so the tail hypothesis `δ^L ≤ …` is trivially satisfied. The predictive is fair everywhere, so EVERY policy is optimal and π reaches t = 1/3 by construction rather than being forced to it. State this degeneracy in the paper. |

## Weaker than the order's target (parent stays OPEN or paper-only)
1. **F**: the order asks for the ε = 0 a.s. convergence r(H_t) → ½, "formalize the path measure and
   monotone-convergence step … or label them paper-only", and "recover the old non-tie count by z = ½". None
   of these is a Lean conjunct. Only the finite-horizon expectation bounds are proved (PATHAS is pending).
2. **E1+ / Cor 4.2**: the a.s. forms are likewise not in Lean.
3. **G1**: only matching pennies is proved. The finite constant-sum games, ε_i = 0 ⇒ g_t → 0 a.s., the expected
   gap-exceedance counts and the Paper 4 reuse are not in Lean. G1 is OPEN and only G1-bin is PROVED_LEAN.
4. **G3**: the "maximal dominance constants at the last scripted prefix" appear only as `∃ h` upper bounds on
   the best constant. Equality with the best constant and the position `|h| = N` are not stated. This is enough
   for the order's purpose ("rule out an artificially tiny certificate"), but the wording "compute the
   maximal" should be described as an upper bound.
5. **E2**: the order also asks for a truth table combining E1, E2, Thm 4.1 and Thm 5.1, and for corrections to
   the abstract's strict/weak inequalities. These are paper work, not covered by any Lean statement.
6. **A3 below-boundary non-vacuity** (ledger caveat): still owed. E2 sits AT ε = b/2, and Thm 4.1's NV is w = 1
   with count 0.

## Vacuity / conversion risks
- **`w.toReal`, `log(1/w)`**: no risk. `historyMass ν [] = 1` and `evidence P [] ≤ Σ' weight ≤ 1`, so
  `DominatesKernelGame` forces `0 < w ≤ 1`. This excludes w = ⊤ (whose `toReal` would be 0, giving log(1/0) = 0)
  and w > 1, and gives `log(1/w.toReal) ≥ 0`. The same holds for w₂ in `G₂`. E2 uses `ENNReal.ofReal w` with
  0<w<1, and G3 uses `(4)⁻¹ ^ N`. Both are exact.
- **Negative ε** (F, TILT, G1, A3): `EpsOptimalOnPathGame` with ε < 0 is unsatisfiable. Take ρ = π at the root,
  where `π.historyMass [] = 1` and evidence ≥ w > 0. The statements are therefore vacuous for ε < 0 and
  substantive for ε ≥ 0, which is all the claims assert. Harmless, but do not cite them as "∀ ε ∈ ℝ".
- **`predictReal` at zero evidence** (`toReal(x/0) = 0` or `⊤ → 0`): optimality and `pathSum` only reach
  ν-consistent histories, where evidence ≥ w·mass > 0. There is no leak.
- **`normalizedValue = (1−δ)·⨆ k finiteValue`**: the real `iSup` would be junk (0) if the sequence were
  unbounded above. It is bounded for δ < 1 and payoffs in [0,1], so the definition is sound.
- **`G₂` inhabitation (G1, G3)**: both statements are `∀ G₂ : RewardableZeroCounterGame 2 2, (payoff
  hyp) → …`. If no such `G₂` existed, the statements would be vacuous. One does exist: counterMove b = b,
  stageCap = ½, rewardGap = ½. That instance is not constructed in Lean. Recommend a one-line instance
  `mpColumnGame` with `G₂.payoff b a = 1 - u a b` to close this risk.
- **E1 (w = 1)**: it is satisfiable (P = δ_ν, π ≡ ½, any measure kernel ν), so it is not vacuous. A Lean NV is
  not provided.
- **NVA12**: the δ = 0 witness exercises no discount hypothesis (see table).
- **`fromP2Gen` used on row histories** (MutualTwo, MutualLower) with m = n = 2: this is the intended column
  view, not a type pun, because `fromP2Gen` and `toP2Gen` are the same map and the reward flip is involutive in ℚ.
