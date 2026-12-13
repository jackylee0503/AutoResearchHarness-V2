# S2B — step reflective oracles exist (KFG), and step ⇒ reflective

S2A (PROVED; full proof source at `Work/_ref/S2A_proof.lean` in this lean_proj — copy what you need into your attempt; reuse its
`Aux_target` lemmas: `out_bounds` (λ ∈ [0,1], λ0+λ1 ≤ 1), continuity of `hp` in the oracle, lower semicontinuity of
`outProb` on the cube, the clamp trick, and the closed-graph lemma for implications "lsc > p ⇒ coordinate = 1").

## (i) step ⇒ reflective
Given crossing `c` with `λ1 ≤ c ≤ 1 − λ0`: if `p < λ1` then `p < c` so `O = 1`; if `1 − p < λ0` then `p > 1 − λ0 ≥ c` so `O = 0`.

## (ii) existence
Space `E := (Code × List Bool → ℝ) × (Query → ℝ)` (product of Pi spaces; locally convex Hausdorff),
`K := [0,1]^{Code×List Bool} × [0,1]^{Query}`. Correspondence `F (c, O) := {(c', O') ∈ K |
  ∀ T x, λ̃1(O)(T,x) ≤ c'(T,x) ∧ c'(T,x) ≤ 1 − λ̃0(O)(T,x)  ∧
  ∀ (T,x,p), ((p:ℝ) < c(T,x) → O'(T,x,p) = 1) ∧ (c(T,x) < p → O'(T,x,p) = 0)}`.
- Values nonempty (`λ0 + λ1 ≤ 1` gives a nonempty interval; `O'` box with the step pattern) and convex (intervals and
  boxes of coordinates).
- Closed graph: each constraint is closed in `(c,O,c',O')`:
  `λ̃1(O) ≤ c'` ⇔ ¬(c' < λ̃1(O)), and `{c' < λ̃1(O)}` is open since `λ̃1` is lsc and `c'` continuous;
  `c' ≤ 1 − λ̃0(O)` likewise; `(p < c → O' = 1)`: complement `{p < c} ∩ {O' ≠ 1}` open in K (`O' < 1` on K).
- KFG ⇒ fixed point `(c, O)`; then `O` is step with crossing `c` and `λ1 ≤ c ≤ 1 − λ0`, i.e. `IsStepReflective O`
  (coordinates in [0,1] from `O ∈ K`).
