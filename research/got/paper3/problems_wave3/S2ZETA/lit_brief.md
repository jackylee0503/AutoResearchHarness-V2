# Literature brief — S2F
- Leike, Taylor, Fallenstein (UAI 2016) and Leike's thesis Ch. 7 (WHLT v1): Thm 18 — for every reflective oracle there
  is an O-computable agent that is Bayes-optimal for the O-computable mixture (agent queries O about a machine comparing
  action values; recursion theorem for self-reference).
- Fallenstein, Taylor, Christiano (2015): reflective oracles; Kleene's second recursion theorem (Mathlib:
  `Nat.Partrec.Code.fixed_point`, `fixed_point₂`).
- Bellman optimality, policy improvement for discounted MDP/POMDP (standard; S1KFG proof has the Lean version).
- WHLT v1 Thm 20 (dominant ζ = λ̄_Q), footnote 9 (dominance does not identify posterior ratios: avoided here because components are completed BEFORE mixing and ζ1 is shown to have the mixture's exact evidence).
