import Library.GrainOfTruth.Games.ActualPlaySharp

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability

/-- `NVA3` (Paper 3, audit R: genuine non-vacuity for Theorem 4.1 / `actual_play_tie`).
For EVERY `0 ≤ δ < 1` there is an instance of ALL hypotheses of `A3TieStatement` (with `ε = 0`)
such that: the prior has two components, both weights strictly between `0` and `1`; the true
opponent `ν` is a measure kernel that is NOT the prior's mixture; the dominance constant satisfies
`0 < w < 1` and is BINDING (`evidence = w · mass > 0`) at a non-root history; and the non-tie count
along actual play is POSITIVE (`= 1` at every horizon `k ≥ 1`), so the bound of Theorem 4.1 is
tested on a non-trivial instance (it is not claimed to be binding); and the counted non-tie is FORCED:
EVERY on-path exactly optimal policy under `P` strictly prefers one action at the root (`NVA3F`, answering
the audit finding that in `NVA3` every policy is optimal). -/
def NVA3FStatement : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
  ∃ (P : FiniteSemimeasurePrior 2 2 (Fin 2)) (ν : FiniteOpponentSemimeasure 2 2)
    (π : Policy (Fin 2) (Fin 2)) (w : ℝ≥0∞),
    IsMeasureKernel ν ∧ (∀ i, IsMeasureKernel (P.kernel i)) ∧
    (∀ i, 0 < P.weight i ∧ P.weight i < 1) ∧
    DominatesKernelGame matchingPenniesGame P ν w ∧ w < 1 ∧
    GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf π ν ∧
    (0 : ℝ) < (1 - δ) / 2 ∧
    EpsOptimalOnPathGame matchingPenniesGame P δ 0 π ∧
    (∃ h : History (Fin 2) (Fin 2), h ≠ [] ∧ 0 < matchingPenniesGame.historyMass ν h ∧
      matchingPenniesGame.evidence P h = w * matchingPenniesGame.historyMass ν h) ∧
    (∀ k : ℕ, 1 ≤ k →
      GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame ν π
        ({h | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) k [] = 1) ∧
    -- FORCED (not chosen): every on-path exactly optimal policy under `P` is a strict non-tie at the root
    (∀ ρ : Policy (Fin 2) (Fin 2), EpsOptimalOnPathGame matchingPenniesGame P δ 0 ρ →
      (ρ [] 1).toReal ≠ 1 / 2)

namespace NVA3NV
/-- The statement is not trivially true: for `δ ≥ 1` the existence premise is unavailable, and the
conclusion's count is a genuine path sum. Sanity check: the count at horizon `0` is `0`, so the
`1 ≤ k` restriction is necessary. -/
theorem nv_sanity_1 (ν : FiniteOpponentSemimeasure 2 2) (π : Policy (Fin 2) (Fin 2)) :
    GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame ν π
      ({h | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) 0 [] = 0 := rfl
end NVA3NV
