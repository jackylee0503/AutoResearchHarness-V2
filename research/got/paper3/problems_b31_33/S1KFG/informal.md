# S1KFG — KFG ⇒ ReflectiveBridge δ (semantic joint existence)

Full paper proof: research/got/paper3/S1_T_PAPER.md §S1 (reproduced in outline).
Index sets: `H := History (Fin 2) (Fin 2)` (countable), `J := (H × ℚ) × H`. Space `E := (H ⊕ J) → ℝ` (product topology:
Hausdorff, locally convex — Mathlib instances for Pi types), `K := {z | ∀ i, z i ∈ [0,1]}` (compact: `isCompact_univ_pi`/Tychonoff; convex).
Weights `wt : H × ℚ → ℝ≥0∞`, positive, summable to ≤ 1 (encode-based geometric weights).
For z ∈ K: kernels `K^z_{s,t}` with `moveMass u 1 = ofReal (z (inr ((s,t),u)))`, `moveMass u 0 = ofReal (1 − ·)` (measure kernels);
prior `ζ^z := Σ wt(s,t) K^z_{s,t}`.
Correspondence `F(z) := R(z) × C(z)` coordinatewise boxes:
- column coordinate `((s,t),u)`: `{replay bit}` if `|u| < |s|`; `{1}` if `|u| ≥ |s| ∧ p(u) < t`; `{0}` if `> t`; `[0,1]` if `= t`,
  where `p(u) := z (inl u)`;
- row coordinate `h`: `{0}` if `Q^z(h,1) < Q^z(h,0)`, `{1}` if `>`, `[0,1]` if equal; `Q^z(h,a)` = value of forcing `a` at h then playing
  optimally under `ζ^z` (finite-horizon truncation + uniform limit).
Closed graph: each coordinate constraint `{(z, y) | cond(z) < 0 ⇒ y_i = 0, cond(z) > 0 ⇒ y_i = 1}` is closed when `cond` is
continuous (complement open), and the graph is an intersection of such sets plus `K × K`. Continuity of `Q^z(h,a)` in z:
evidence floor `Ev^z(h) ≥ wt(h,t₀) > 0` for reward-consistent h (component (h,t₀) replays h with mass 1), predictive = ratio of
uniformly convergent series of continuous functions, optimal finite-horizon values = finitely many max/sums, uniform tail `δ^D`.
Reward-inconsistent h: evidence 0, constraint irrelevant (choose any rule, e.g. treat Q as 0 = tie).
Fixed point z* (from KFG). Define π*(h) := PMF with `π*(1|h) = z*(inl h)`; ThresholdSemantics fields from the column box
(replay, below/above), `wt_pos`, `dom` (one tsum term). Optimality: π* is greedy w.r.t. Q* at every positive-evidence h, so by the
discounted Bellman/contraction argument `V_{π*} = V* ≥ V_ρ` at every positive-evidence h (truncations: `ApproxBoundary.Aux_target`
`trunc`, `trunc_step`, `trunc_tendsto`; Bellman: `ZeroSumGen.Aux_target.bellman`).
Simplification available: the row correspondence may use the `D`-truncated `Q` for EVERY finite D? No — use the exact Q (limit);
continuity holds by uniform convergence. Alternatively reduce to δ-discounted values on `H` only.
If you find an unconditional proof (not using KFG) that is also fine.
