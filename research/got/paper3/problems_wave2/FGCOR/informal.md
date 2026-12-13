# FGCOR — F count recovery, G1 exceedance counts and a.s. convergence, G₂ instance

(a) `ThresholdHalf π ν`: if `π(1|h) > 1/2` then `ν(0|h) = 1`, so `ν(1|h) = 0` (IsMeasureKernel: sum = 1) and
    `|0 − 1/2| = 1/2`; if `< 1/2` then `ν(1|h) = 1`. ENNReal→real: `toReal 1 = 1`, `toReal 0 = 0`.
(b) Matching pennies: `saddleGap2 ≥ 0` (max_a u(a,q) ≥ 1/2 ≥ min_c u(p,c) since u(0,·)+u(1,·) = 1 pointwise).
    With ε₁ = ε₂ = 0, `Paper3.MutualTwo.mutual_two` gives `pathSum ((max 0 (b g))²) k [] ≤ C`. Pointwise
    `1[g > η] ≤ (b g)² / (b η)²` (b > 0, η > 0, g ≥ 0), and `pathSum` is monotone and linear in `f`
    (nonnegative weights; prove `pathSum (c • f) = c • pathSum f` and monotonicity by induction on k).
(c) Same with `Paper3.MutualFinite.mutual_finite` (finite games). Nonnegativity of `saddleGap` in the finite case:
    `sup_a Σ_c q(c) u(a,c) ≥ Σ_a p(a) Σ_c q(c) u(a,c) ≥ inf_c Σ_a p(a) u(a,c)` (mixtures).
    Actually (c) does not even need `g ≥ 0`: on `{g > η}` we have `g > η > 0` so `(max 0 (b g))² ≥ (bη)²`.
(d) Path measure: `Paper3.PathMeasure.PathAS.pathMeasure π₁ σ` with `σ h := π₂ (fromP2Gen h)`. Its true column kernel
    `kernelOfPMF σ` equals `p1AsOppGen π₂` (same `moveMass` pointwise: both are `π₂ (fromP2Gen h) b`; use
    structure ext on `FiniteOpponentSemimeasure`). COPY the private lemmas `lintegral_path_sum` and
    `ae_cost_tendsto_zero` (and their helpers `measurable_history_cost`, `step_mass`, `histFin_extend`,
    `pathSum_nonneg`, `lintegral_partial`, `lintegral_head`, `lintegral_cost_sum`) from
    `Library/GrainOfTruth/Games/PathMeasure.lean` (namespace `Paper3.PathMeasure.Aux_target`, private) into the attempt;
    apply `ae_cost_tendsto_zero` with `f = (max 0 (b g))²` and bound C from `mutual_two`; then `g ≥ 0` and `b > 0`
    give `g(H_n) → 0` (`abs_tendsto_zero_of_sq` pattern).
(e) `G₂.payoff b a := 1 − 1[a = b]` = `1[a ≠ b]`; `counterMove b := b` (payoff 0), `counter_best_pos`: the other row
    has payoff 1; `stageCap := 1/2` (for every mixed p one column has expected payoff ≤ 1/2); `rewardGap := 1/2`,
    every row earns 1 against the other column. Model on `matchingPenniesGame`'s definition in
    `MatchingPenniesDiscountCountability.lean`.
