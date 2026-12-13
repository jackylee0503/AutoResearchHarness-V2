# EPLUS — Ω(k / log k) non-ties at the boundary ε = (1 − δ)/2, any 0 < w < 1

Same construction as EQ2 (proved: `Paper3.ForcedEndpoint.forced_endpoint`, file `Library/GrainOfTruth/Games/ForcedEndpoint.lean`;
COPY its construction and lemmas) with a slower event-size sequence.

## Parameters
- `a := min (1/8) ((1 − w)/2)`; `q_j := a / ((j+1)(j+2))` (so `Σ_j q_j = a` telescoping, `q_j ≤ a ≤ 1/8`).
- Gaps `m_j ≥ 1` with `δ^{m_j} ≤ q_j` and `m_j ≤ 1 + C·log(j+2)` where `C` depends on δ, w only:
  for δ = 0 take `m_j = 1`; for 0 < δ < 1, `m_j := Nat.ceil (Real.log (1/q_j) / Real.log (1/δ)) + 1` (so `δ^{m_j} ≤ q_j`).
  Since `1/q_j ≤ (j+2)²/a`: `m_j ≤ 2 + (log(1/a) + 2 log(j+2))/log(1/δ) ≤ C₁ · log(j+2) + C₂`.
- Event depths `e 0 = 0`, `e (j+1) = e j + m_j`. Strictly increasing.
- At event depth `n = e j`: `π(1) = 1/2 + q_j/2`, `ν(1) = 0`, `μ(1) = q_j`; elsewhere all three are 1/2.

## Hypotheses (identical proofs to EQ2)
- Dominance: `mass_μ(h) ≥ (1 − Σ_{j: e j < |h|} q_j)·mass_ν(h) ≥ (1 − a)·mass_ν(h) ≥ w·mass_ν(h)` (`1 − a ≥ (1+w)/2 ≥ w`).
- Not attained as 1: `h₁ = [(0, percept 0 0)]`, `mass_ν = 1`, `mass_μ = 1 − q_0 < 1`.
- Global (1−δ)/2-optimality: potential `U(n) = δ^{next(n) − n}/2`; at events
  `ℓ + δ^{m_j}/2 ≤ (1/2 − q/2 − q²) + q/2 ≤ 1/2` — the only property of the gaps used is `δ^{m_j} ≤ q_j`. Rest verbatim from EQ2.

## Counting
- Depth-only ⇒ `ntCount ν π k = #{j : e j < k}` (EQ2 proved `pathSum … (e j + 1) [] = j + 1` by the same depth-only lemma).
- δ = 0: `m_j = 1`, `e j = j`, every depth is an event ⇒ `ntCount k = k`.
- Lower bound: `e j ≤ Σ_{i<j} m_i ≤ j·(C₁ log(j+2) + C₂) ≤ C₃ · (j+1) · log(j+2)` (use log(j+2) ≥ log 2 > 0).
  For `k ≥ K`, let `J := ⌊c₀ k / log(k+2)⌋` with `c₀ := 1/(2C₃)` (or smaller); show `e J < k` for k large (since `J+1 ≤ 2c₀k/log(k+2)`
  and `log(J+2) ≤ log(k+2)`), so `ntCount k ≥ J + 1 ≥ c₀ k / log(k+2)`. Choose `c := c₀`, K large enough that `J ≥ 1` arithmetic works;
  any explicit sufficient K is fine.
- Do NOT claim optimality of the rate.
