# S2A — machine semantics + existence of a reflective oracle (KFG premise)

## Part (i): semantic sanity
For `O` with values in [0,1]: by induction on n (generalizing σ), `0 ≤ hp O T x b n σ ≤ 1`,
`hp … false n σ + hp … true n σ ≤ 1`, and `hp n σ ≤ hp (n+1) σ` (monotone in depth: at n = 0 the value is 0;
the recursion is a convex combination with weights `1/2,1/2` or `O q, 1 − O q`). Hence `outProb = ⨆ n hp n []` is a
bounded monotone supremum (`ciSup`, `Real.iSup` with `BddAbove`), nonnegative, and
`⨆ a_n + ⨆ b_n = ⨆ (a_n + b_n) ≤ 1` for monotone sequences (`ciSup_add_ciSup`-style or limits: both converge,
`tendsto_atTop_ciSup`, sum of limits).

## Part (ii): KFG ⇒ reflective oracle (Fallenstein, Taylor, Christiano 2015, Thm 1 proof)
- `E := Query → ℝ` with the product topology (Hausdorff, locally convex: Mathlib Pi instances), `K := {O | ∀ q, O q ∈ [0,1]}`:
  compact (`isCompact_univ_pi` on `Set.pi univ (fun _ => Icc 0 1)`), convex, nonempty.
- Continuity: for fixed `T x b n σ`, `O ↦ hp O T x b n σ` is continuous on E (induction on n; each step uses finitely
  many coordinates `O q` via `continuous_apply`). Hence `O ↦ outProb O T x b` is lower semicontinuous on K
  (supremum of continuous functions; monotone in n on K). So `{O ∈ K | p < outProb O T x 1}` is relatively open.
- Correspondence `F O := {O' | ∀ q, O' q ∈ A(O, q)}`, `A(O,q) = {1}` if `p < λ1`, `{0}` if `1 − p < λ0`, `[0,1]` otherwise
  (`q = (T,x,p)`; the first two cases are exclusive on K because `λ0 + λ1 ≤ 1`, part (i)). Values: nonempty, convex, ⊆ K.
- Closed graph: `{(O,O') | O ∈ K ∧ O' ∈ F O} = (K × K) ∩ ⋂_q C_q` with
  `C_q = {(O,O') | (p < λ1(O) → O' q = 1) ∧ (1 − p < λ0(O) → O' q = 0)}`. Complement of each implication within K × K is
  `{p < λ1(O)} × {O' q ≠ 1}` — careful: open∩open only if `{O' q ≠ 1}` is open in K (it is: `{O' q < 1}` relatively).
  Product of relatively open sets is relatively open, so `C_q ∩ (K×K)` is closed. Intersections of closed sets are closed.
  Since `E` is not compact, use: closed in `E × E` = closed set `K × K` (closed: `isClosed_set_pi`) intersected with
  `C_q ∪ (K×K)ᶜ`-style formulation; simplest: show `{(O,O') ∈ K×K | λ1(O) > p ∧ O' q < 1}` is open in `K × K`
  by lower semicontinuity extended to E: define `λ̃(O) := outProb (clamp ∘ O)` with `clamp = max 0 ∘ min 1` (continuous),
  then `λ̃` is lsc on all of E and equals `λ` on K. Use `λ̃` in the correspondence.
- KFG gives `O ∈ K` with `O ∈ F O`: that is exactly `IsReflective O`.
Note: `Query` is countable (Encodable), but KFG is stated for any locally convex Hausdorff space, so countability is not needed.
