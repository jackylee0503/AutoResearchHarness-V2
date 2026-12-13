# NVA3 — genuine non-vacuity for Theorem 4.1 (w < 1, positive count, binding dominance)

## Construction (works for every 0 ≤ δ < 1, ε = 0)
- `K c` (c : Fin 2): `moveMass h b = if h = [] then (if b = c then 1 else 0) else 2⁻¹` (measure kernel).
- `P`: Index `Fin 2`, `kernel = K`, `weight i = 2⁻¹` (both in (0,1), total = 1).
- `ν := K 1`, `w := 2⁻¹` (`0 < w < 1`).
- `π`: `π [] = PMF.ofFintype ![3/4, 1/4]` (so `π(1|[]) = 1/4 < 1/2`), `π h = uniform` for `h ≠ []`.

## Checks
- Dominance `w·mass_ν(h) ≤ evidence_P(h)`: `evidence = Σ_i 2⁻¹ mass_{K i}(h) ≥ 2⁻¹ mass_{K 1}(h)` (one term of the sum; `ENNReal.le_tsum`).
- Binding: `h₁ = [(a, percept a 1)]` (any a): `mass_ν h₁ = 1`, `mass_{K 0} h₁ = 0`, so `evidence = 2⁻¹ = w · 1`.
- ThresholdHalf: at `[]`, `π(1) = 1/4 < 1/2` and `ν.moveMass [] 1 = 1`; elsewhere `π(1) = 1/2` (no constraint).
- Optimality (ε = 0, every δ): the posterior predictive is `1/2` at EVERY positive-evidence history:
  at `[]`: `(2⁻¹·1[b=0] + 2⁻¹·1[b=1])/1 = 2⁻¹`; at nonempty `h` with evidence > 0 exactly one component `K c` (c = first column of h)
  has positive mass and its next move is `2⁻¹`. So every policy's normalized value is `1/2` at every positive-evidence h:
  stage reward `Σ_c q(c)·1[a=c] = 1/2` for each a, then induction through `trunc_step`/`trunc_tendsto`
  (`ApproxBoundary.Aux_target`) or `bellman` (`ZeroSumGen.Aux_target.bellman`, see `FairResponse.lean` NV `value_half` for δ=0
  and `MatchingPenniesDiscountCountability.Aux_target.uniform_value`). Cleanest: show `finiteValue k` (or `trunc`) of ANY ρ equals the
  same closed form `(1 − δ^k)/2`-type expression by induction on k using that the predictive is 1/2 at all positive-evidence descendants
  (children of positive-evidence histories that are reward-consistent keep positive evidence or contribute weight 0).
- Count: `NT = {[]}`. `pathSum f (k+1) [] = f [] + Σ_a Σ_b … pathSum f k (child)`, and every child is nonempty so `f = 0` along all
  further depths (`pathSum f k h = 0` when `h ≠ []`, by induction since descendants of nonempty histories are nonempty and π is uniform there).
  Weights: `Σ_a Σ_b π(a)ν(b) = 1`. Hence `= 1` for every `k ≥ 1`.
- `(0:ℝ) < (1 − δ)/2` from `δ < 1`.
