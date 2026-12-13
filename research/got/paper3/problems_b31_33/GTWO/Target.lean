import Library.GrainOfTruth.Games.ActualPlaySharp
import Library.GrainOfTruth.Games.FairResponse
import Library.GrainOfTruth.Games.MergeN

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability

/-- `GTWO` (Paper 3 continuation, target G2: stronger patience dependence), matching pennies.
Measure prior `P` dominating the measure kernel `ν` with constant `w`, ANY row policy `π`,
`0 ≤ δ < 1`, `b = 1 − δ`, `D = simGap P ν π δ` (played-value prediction gap
`|V_P(π;h) − V_ν(π;h)|`).
(i) Stopping-time energy bound: `E Σ_{t<k} D(H_t)² ≤ ln(1/w) / (2b)` at every horizon (improves the
    `b⁻²` obtained from the TV recursion `D ≤ d + δ E D` to `b⁻¹`).
(ii) F with the improved constant: if moreover `ν` is the threshold-`1/2` opponent of `π` and `π` is
    on-path `ε`-optimal under `P` (any `ε`), then
    `E Σ_{t<k} [b·|ν(1|H_t) − 1/2| − ε]_+² ≤ (b² + b⁻¹)·ln(1/w)`;
(iii) at `ε = 0`: `E Σ_{t<k} (ν(1|H_t) − 1/2)² ≤ (1 + b⁻³)·ln(1/w)`. -/
def G2Statement : Prop :=
  ∀ (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (ν : FiniteOpponentSemimeasure 2 2)
    (π : Policy (Fin 2) (Fin 2)) (w : ℝ≥0∞) (δ : ℝ),
    IsMeasureKernel ν → (∀ i, IsMeasureKernel (P.kernel i)) →
    DominatesKernelGame matchingPenniesGame P ν w →
    0 ≤ δ → δ < 1 →
    (∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame ν π
        (fun h => GrainOfTruth.Games.ActualPlayLocal.simGap P ν π δ h ^ 2) k [] ≤
      Real.log (1 / w.toReal) / (2 * (1 - δ))) ∧
    (GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf π ν → ∀ ε : ℝ,
      EpsOptimalOnPathGame matchingPenniesGame P δ ε π →
      (∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame ν π
          (fun h => (max 0 ((1 - δ) * |(ν.moveMass h 1).toReal - 1 / 2| - ε)) ^ 2) k [] ≤
        ((1 - δ) ^ 2 + 1 / (1 - δ)) * Real.log (1 / w.toReal)) ∧
      (ε = 0 → ∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame ν π
          (fun h => ((ν.moveMass h 1).toReal - 1 / 2) ^ 2) k [] ≤
        (1 + 1 / (1 - δ) ^ 3) * Real.log (1 / w.toReal)))

theorem target : G2Statement := sorry
