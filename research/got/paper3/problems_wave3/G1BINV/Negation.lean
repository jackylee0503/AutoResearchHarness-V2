import Library.GrainOfTruth.Games.ActualPlaySharp
import Library.GrainOfTruth.Games.StoppingEnergy
import Library.GrainOfTruth.Games.MutualTwo

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability

/-- Actual stage saddle gap in matching pennies at row-coordinate history `h`: with `p = π₁(·|h)` the
row's actual mixed action and `q = ν(·|h)` the column's actual mixed action (`ν = p1AsOppGen π₂`, the
column's policy read in row coordinates), `g = max_a u(a, q) − min_c u(p, c)`, `u(a,c) = 1[a = c]`. -/
noncomputable def saddleGap2 (π₁ : Policy (Fin 2) (Fin 2)) (ν : FiniteOpponentSemimeasure 2 2)
    (h : History (Fin 2) (Fin 2)) : ℝ :=
  max (∑ c : Fin 2, (ν.moveMass h c).toReal * (matchingPenniesGame.payoff 0 c : ℝ))
      (∑ c : Fin 2, (ν.moveMass h c).toReal * (matchingPenniesGame.payoff 1 c : ℝ)) -
  min (∑ a : Fin 2, (π₁ h a).toReal * (matchingPenniesGame.payoff a 0 : ℝ))
      (∑ a : Fin 2, (π₁ h a).toReal * (matchingPenniesGame.payoff a 1 : ℝ))

/-- `G1BINV` (Paper 3 continuation, target G2-in-G1: the `b⁻¹` patience constant for two Bayesian players in matching pennies, no uniform
margin). Row player: measure prior `P₁` over column kernels in row coordinates, policy `π₁`, on-path
`ε₁`-optimal in `matchingPenniesGame`. Column player: measure prior `P₂` over row kernels in its own
coordinates, policy `π₂`, on-path `ε₂`-optimal in its own game `G₂` (`G₂.payoff b a = 1 − u(a, b)`,
constant-sum). Common `0 ≤ δ < 1`, mutual dominance with constants `w₁, w₂`. Then along true play
`π₁ × π₂` (read in row coordinates), at every horizon `k`,
`E Σ_{t<k} [b·g_t − ε₁ − ε₂]_+² ≤ 2(b² + b⁻¹)·ln(1/(w₁ w₂))`, `b = 1 − δ`. -/
def Mutual2BinvStatement : Prop :=
  ∀ (G₂ : RewardableZeroCounterGame 2 2) (I₁ I₂ : Type)
    (P₁ : FiniteSemimeasurePrior 2 2 I₁) (P₂ : FiniteSemimeasurePrior 2 2 I₂)
    (π₁ π₂ : Policy (Fin 2) (Fin 2)) (w₁ w₂ : ℝ≥0∞) (δ ε₁ ε₂ : ℝ),
    (∀ a b, G₂.payoff b a = 1 - matchingPenniesGame.payoff a b) →
    (∀ i, IsMeasureKernel (P₁.kernel i)) → (∀ j, IsMeasureKernel (P₂.kernel j)) →
    0 ≤ δ → δ < 1 →
    DominatesKernelGame matchingPenniesGame P₁ (p1AsOppGen π₂) w₁ →
    DominatesKernelGame G₂ P₂ (p1AsOppGen π₁) w₂ →
    EpsOptimalOnPathGame matchingPenniesGame P₁ δ ε₁ π₁ →
    EpsOptimalOnPathGame G₂ P₂ δ ε₂ π₂ →
    ∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame (p1AsOppGen π₂) π₁
        (fun h => (max 0 ((1 - δ) * saddleGap2 π₁ (p1AsOppGen π₂) h - ε₁ - ε₂)) ^ 2) k [] ≤
      2 * ((1 - δ) ^ 2 + 1 / (1 - δ)) * Real.log (1 / (w₁.toReal * w₂.toReal))

theorem target_neg : ¬ Mutual2BinvStatement := sorry
