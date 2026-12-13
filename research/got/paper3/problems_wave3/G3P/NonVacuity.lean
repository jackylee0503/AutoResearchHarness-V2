import Library.GrainOfTruth.Games.ActualPlaySharp

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability

/-- Same saddle gap as in `MUTUAL2`. -/
noncomputable def saddleGap2 (π₁ : Policy (Fin 2) (Fin 2)) (ν : FiniteOpponentSemimeasure 2 2)
    (h : History (Fin 2) (Fin 2)) : ℝ :=
  max (∑ c : Fin 2, (ν.moveMass h c).toReal * (matchingPenniesGame.payoff 0 c : ℝ))
      (∑ c : Fin 2, (ν.moveMass h c).toReal * (matchingPenniesGame.payoff 1 c : ℝ)) -
  min (∑ a : Fin 2, (π₁ h a).toReal * (matchingPenniesGame.payoff a 0 : ℝ))
      (∑ a : Fin 2, (π₁ h a).toReal * (matchingPenniesGame.payoff a 1 : ℝ))

/-- `LOWER` (Paper 3 continuation, target G3: matching lower family in log weight at fixed δ).
For every `0 ≤ δ < 1` and `N ≥ 1` there are policies and two-component measure priors (truth with
weight `w = 4^{-N}`, an open-loop base with weight `1 − w`) such that BOTH players are GLOBALLY
EXACTLY optimal (every positive-evidence history, every deviation) in their own games, mutual
dominance holds with `w₁ = w₂ = 4^{-N}`, the actual saddle gap is `1` for the first `N` rounds and
`0` afterwards, so `E Σ_{t<k} [b g_t]² = b²·min(k, N)` — matching the `ln(1/(w₁w₂)) = 2N ln 4`
order of `MUTUAL2` at fixed δ — and the dominance constants cannot be improved beyond
`w + (1−w)4^{-N}` (row) and `w + (1−w)(3/4)^N` (column), witnessed at the last scripted prefix. -/
def LowerPinnedStatement : Prop :=
  ∀ (G₂ : RewardableZeroCounterGame 2 2),
    (∀ a b, G₂.payoff b a = 1 - matchingPenniesGame.payoff a b) →
    ∀ (δ : ℝ) (N : ℕ), 0 ≤ δ → δ < 1 → 1 ≤ N →
    ∃ (π₁ π₂ : Policy (Fin 2) (Fin 2)) (P₁ : FiniteSemimeasurePrior 2 2 (Fin 2))
      (P₂ : FiniteSemimeasurePrior 2 2 (Fin 2)),
      (∀ i, IsMeasureKernel (P₁.kernel i)) ∧ (∀ j, IsMeasureKernel (P₂.kernel j)) ∧
      DominatesKernelGame matchingPenniesGame P₁ (p1AsOppGen π₂) ((4 : ℝ≥0∞)⁻¹ ^ N) ∧
      DominatesKernelGame G₂ P₂ (p1AsOppGen π₁) ((4 : ℝ≥0∞)⁻¹ ^ N) ∧
      (∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
        0 < matchingPenniesGame.evidence P₁ h →
        matchingPenniesGame.normalizedValue P₁ ρ δ h ≤
          matchingPenniesGame.normalizedValue P₁ π₁ δ h) ∧
      (∀ (g : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
        0 < G₂.evidence P₂ g →
        G₂.normalizedValue P₂ ρ δ g ≤ G₂.normalizedValue P₂ π₂ δ g) ∧
      (∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame (p1AsOppGen π₂) π₁
        (fun h => ((1 - δ) * saddleGap2 π₁ (p1AsOppGen π₂) h) ^ 2) k [] =
          (1 - δ) ^ 2 * (min k N : ℕ)) ∧
      -- pointwise: the stage saddle gap is 1 at every positive-probability actual-play history before depth N, 0 after
      (∀ h : History (Fin 2) (Fin 2), 0 < matchingPenniesGame.historyMass (p1AsOppGen π₂) h →
        (∀ i (hi : i < h.length), 0 < π₁ (h.take i) (h.get ⟨i, hi⟩).1) →
        saddleGap2 π₁ (p1AsOppGen π₂) h = if h.length < N then 1 else 0) ∧
      (∃ h : History (Fin 2) (Fin 2), h.length = N ∧ matchingPenniesGame.historyMass (p1AsOppGen π₂) h = 1 ∧
        matchingPenniesGame.evidence P₁ h =
          (4 : ℝ≥0∞)⁻¹ ^ N + (1 - (4 : ℝ≥0∞)⁻¹ ^ N) * (4 : ℝ≥0∞)⁻¹ ^ N) ∧
      (∃ g : History (Fin 2) (Fin 2), g.length = N ∧ G₂.historyMass (p1AsOppGen π₁) g = 1 ∧
        G₂.evidence P₂ g =
          (4 : ℝ≥0∞)⁻¹ ^ N + (1 - (4 : ℝ≥0∞)⁻¹ ^ N) * (3 / 4 : ℝ≥0∞) ^ N)

namespace LowerNV
/-- Consistency with the `MUTUAL2` upper bound (so the family is not contradicting G1): with
`w₁ = w₂ = 4^{-N}`, `b²·N ≤ 2(b² + b⁻²)·ln(1/(w₁w₂)) = 2(b² + b⁻²)·2N·ln 4`. -/
theorem consistent_with_upper (δ : ℝ) (N : ℕ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (1 - δ) ^ 2 * (N : ℝ) ≤
      2 * ((1 - δ) ^ 2 + 1 / (1 - δ) ^ 2) *
        Real.log (1 / (((4 : ℝ)⁻¹ ^ N) * ((4 : ℝ)⁻¹ ^ N))) := by
  have hb : 0 < 1 - δ := by linarith
  have hlog : Real.log (1 / (((4 : ℝ)⁻¹ ^ N) * ((4 : ℝ)⁻¹ ^ N))) = 2 * N * Real.log 4 := by
    rw [one_div, ← pow_two, ← pow_mul, inv_pow, inv_inv, Real.log_pow]
    push_cast; ring
  have h4 : (1 : ℝ) / 2 ≤ Real.log 4 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  rw [hlog]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hb2 : 0 ≤ 1 / (1 - δ) ^ 2 := by positivity
  nlinarith [mul_nonneg (mul_nonneg hb2 hN) (show (0:ℝ) ≤ Real.log 4 by linarith),
    mul_nonneg (sq_nonneg (1 - δ)) hN]
end LowerNV
