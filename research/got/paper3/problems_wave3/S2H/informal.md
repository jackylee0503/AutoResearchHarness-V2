# S2H — the literal oracle bridge

Ingredients (proved, proofs in `Work/_ref/`): S2A (`KFG → ∃ O reflective`, semantics lemmas), S2B (`KFG → ∃ O` step
reflective, and step ⇒ reflective), S2C (crossing points unique, C3, bisection sampler code), S2F (`∀ δ:ℚ, ∀ step RO O,
∀ completion cr, ∃ agent A` halting and globally optimal under `zeta cr`).

1. `O`: S2B. `cr T y`: choose the crossing point (exists by `IsStepReflective`; `Classical.choose`).
2. `A`: S2F applied to `O`, `cr`.
3. Threshold machines `M s t` (genuine codes, built like the S2C sampler via `Primrec` + `exists_code`): on input
   `x`, let `u` = decode of `x` (rounds of 2 bits; `|u| = |x|/2`); if `|u| < |s|` output the observed column bit
   `s[|u|].2.observation`; else make ONE query `(A, x, t)` and output the COMPLEMENT of the answer.
   `M` halts surely ⇒ by C3 `cr (M s t) x = outProb O (M s t) x true`. For `|u| ≥ |s|`:
   `outProb O (M s t) x true = 1 − O(A, x, t)`. A halts a.s. ⇒ (C3) its crossing point is `λ_A(1|x) = π_A(1|u)`;
   step property: `π_A(1|u) < t ⇒ O(A,x,t) = 0 ⇒ column plays 1 surely`; `> t ⇒ O = 1 ⇒ column 0 surely`.
   `machKernel` uses `bern (cr …)`, so `moveMass = 1` exactly in those cases; replay case likewise.
   NB `decide`/`Fin 2` conversions: `enc` writes `decide (obs = 1)`.
4. `ReflectiveBridge δ`: build `ThresholdSemantics (policyOf O A)` with `Index := Code`, `ζ := zeta cr`,
   `ζ_measure` (bern sums to 1), `thr s t := machKernel cr (M s t)`, `wt s t := wt (M s t)` (positive),
   `dom`: `wt T * historyMass (kernel T) h ≤ Σ_T' wt T' * historyMass … = evidence` (`ENNReal.le_tsum`; check the
   library definition of `evidence`). `GloballyOptimal` from step 2.

**Premise.** The statement now takes `S2FStatement` (the literal optimal-agent theorem, proved separately in the S2F run) as a HYPOTHESIS: use it to obtain the agent `A` for the given `O`, `cr` and rational `δ`; do not reprove it. Final assembly composes the two proofs.
