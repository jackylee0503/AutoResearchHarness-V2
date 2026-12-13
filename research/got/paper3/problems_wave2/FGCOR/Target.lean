import Library.GrainOfTruth.Games.MutualTwo
import Library.GrainOfTruth.Games.MutualFinite
import Library.GrainOfTruth.Games.PathMeasure
import Library.GrainOfTruth.Games.FairResponse

open scoped ENNReal BigOperators Topology
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open MeasureTheory Filter
open Paper3.PathMeasure.PathAS

/-- `FGCOR` (Paper 3 continuation; closes the AUDIT2 gaps for F and G1).
(a) F recovers the old non-tie count: under `ThresholdHalf`, at every non-tie history the true column is
    deterministic, `|ν(1|h) − 1/2| = 1/2`.
(b) G1 (matching pennies), exact optimality `ε₁ = ε₂ = 0`: expected gap-exceedance counts,
    `E #{t < k : g_t > η} ≤ 2(b² + b⁻²) ln(1/(w₁w₂)) / (bη)²` for every `η > 0` and horizon `k`.
(c) The same for finite games in the library class (`Paper3.MutualFinite.saddleGap`).
(d) G1 almost surely (matching pennies, `ε₁ = ε₂ = 0`): under the Ionescu-Tulcea law of actual play of
    `π₁` (row) against `π₂` read in row coordinates, `g(H_n) → 0` almost surely. (No deterministic
    last-error time is claimed.)
(e) The column game of matching pennies exists in the library class (the `G₂` hypothesis of
    `mutual_two` is satisfiable). -/
def FGCorStatement : Prop :=
  (∀ (π : Policy (Fin 2) (Fin 2)) (ν : FiniteOpponentSemimeasure 2 2),
    IsMeasureKernel ν → GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf π ν →
    ∀ h : History (Fin 2) (Fin 2), (π h 1).toReal ≠ 1 / 2 →
      |(ν.moveMass h 1).toReal - 1 / 2| = 1 / 2) ∧
  (∀ (G₂ : RewardableZeroCounterGame 2 2) (I₁ I₂ : Type)
    (P₁ : FiniteSemimeasurePrior 2 2 I₁) (P₂ : FiniteSemimeasurePrior 2 2 I₂)
    (π₁ π₂ : Policy (Fin 2) (Fin 2)) (w₁ w₂ : ℝ≥0∞) (δ η : ℝ),
    (∀ a b, G₂.payoff b a = 1 - matchingPenniesGame.payoff a b) →
    (∀ i, IsMeasureKernel (P₁.kernel i)) → (∀ j, IsMeasureKernel (P₂.kernel j)) →
    0 ≤ δ → δ < 1 → 0 < η →
    DominatesKernelGame matchingPenniesGame P₁ (p1AsOppGen π₂) w₁ →
    DominatesKernelGame G₂ P₂ (p1AsOppGen π₁) w₂ →
    EpsOptimalOnPathGame matchingPenniesGame P₁ δ 0 π₁ →
    EpsOptimalOnPathGame G₂ P₂ δ 0 π₂ →
    (∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame (p1AsOppGen π₂) π₁
        ({h | η < Paper3.MutualTwo.saddleGap2 π₁ (p1AsOppGen π₂) h}.indicator (fun _ => (1 : ℝ))) k [] ≤
      2 * ((1 - δ) ^ 2 + 1 / (1 - δ) ^ 2) * Real.log (1 / (w₁.toReal * w₂.toReal)) /
        ((1 - δ) * η) ^ 2) ∧
    (∀ᵐ ω ∂(pathMeasure π₁ (fun h => π₂ (fromP2Gen h))),
      Tendsto (fun n => Paper3.MutualTwo.saddleGap2 π₁ (p1AsOppGen π₂) (histOf ω n)) atTop (𝓝 0))) ∧
  (∀ (m n : ℕ) [NeZero m] [NeZero n] (G : RewardableZeroCounterGame m n)
    (G₂ : RewardableZeroCounterGame n m) (v : ℝ) (I₁ I₂ : Type)
    (P₁ : FiniteSemimeasurePrior m n I₁) (P₂ : FiniteSemimeasurePrior n m I₂)
    (π₁ : Policy (Fin m) (Fin n)) (π₂ : Policy (Fin n) (Fin m)) (w₁ w₂ : ℝ≥0∞) (δ η : ℝ),
    (∀ a b, G₂.payoff b a = 1 - G.payoff a b) →
    (∃ p_sec : PMF (Fin m), ∀ b : Fin n, v ≤ ∑ a : Fin m, (p_sec a).toReal * (G.payoff a b : ℝ)) →
    (∃ q_sec : PMF (Fin n), ∀ a : Fin m, 1 - v ≤ ∑ b : Fin n, (q_sec b).toReal * (G₂.payoff b a : ℝ)) →
    (∀ i, IsMeasureKernel (P₁.kernel i)) → (∀ j, IsMeasureKernel (P₂.kernel j)) →
    0 ≤ δ → δ < 1 → 0 < η →
    DominatesKernelGame G P₁ (p1AsOppGen π₂) w₁ →
    DominatesKernelGame G₂ P₂ (p1AsOppGen π₁) w₂ →
    EpsOptimalOnPathGame G P₁ δ 0 π₁ →
    EpsOptimalOnPathGame G₂ P₂ δ 0 π₂ →
    ∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum G (p1AsOppGen π₂) π₁
        ({h | η < Paper3.MutualFinite.saddleGap G π₁ (p1AsOppGen π₂) h}.indicator (fun _ => (1 : ℝ))) k [] ≤
      2 * ((1 - δ) ^ 2 + 1 / (1 - δ) ^ 2) * Real.log (1 / (w₁.toReal * w₂.toReal)) /
        ((1 - δ) * η) ^ 2) ∧
  (∃ G₂ : RewardableZeroCounterGame 2 2, ∀ a b, G₂.payoff b a = 1 - matchingPenniesGame.payoff a b)

theorem target : FGCorStatement := sorry
