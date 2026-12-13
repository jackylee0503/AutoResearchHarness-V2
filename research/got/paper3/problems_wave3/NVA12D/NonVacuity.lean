import Library.GrainOfTruth.Games.ForcedMixing
import Library.GrainOfTruth.Games.MovingTarget

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open GrainOfTruth.Games.DetCapCollapse
open GrainOfTruth.Games.ForcedMixing
open GrainOfTruth.Games.MovingTarget

/-- `NVA12D` (Paper 3, audit R: genuine two-component non-vacuity for Theorems 3.2 and 3.3, with a
STRICTLY POSITIVE discount `δ > 0` so the discount hypotheses `δ^L ≤ …` are exercised — AUDIT2 finding on NVA12).
(A1) There are a prior with two components, BOTH weights strictly between `0` and `1`, a row policy
`π`, a level `t`, `δ`, `L` and a dominance constant `0 < w < 1` such that every hypothesis of
`forced_mixing` holds at `s = []` with `ε = 0`, the root is NOT a tie (`π(1|[]) ≠ t`), and the
dominance inequality is BINDING (`evidence = w`) at a non-root history of the tested region.
(A2) The same for `moving_target` with a non-constant target function `t(h)`. -/
def NVA12DStatement : Prop :=
  (∃ (P : FiniteSemimeasurePrior 2 2 (Fin 2)) (π : Policy (Fin 2) (Fin 2)) (t δ : ℝ)
      (w : ℝ≥0∞) (L : ℕ),
    (∀ i, 0 < P.weight i ∧ P.weight i < 1) ∧ (∀ i, IsMeasureKernel (P.kernel i)) ∧
    0 < t ∧ t < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < L ∧ δ ^ L ≤ ((1 - max t (1 - t)) - 0) / 4 ∧
    (∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.evidence P h →
      matchingPenniesGame.normalizedValue P ρ δ h ≤
        matchingPenniesGame.normalizedValue P π δ h + 0) ∧
    matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp [] (thresholdOpp π t))) [] = 1 ∧
    0 < w ∧ w < 1 ∧
    (∀ u : History (Fin 2) (Fin 2), [] <+: u →
        u.length ≤ ([] : History (Fin 2) (Fin 2)).length + detcapDepth 2 w 1 (max t (1 - t)) 0 L →
        matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp [] (thresholdOpp π t))) u = 1 →
        (∀ v : History (Fin 2) (Fin 2), [] <+: v → v <+: u → v.length < u.length →
          (π v 1).toReal ≠ t) →
        w ≤ matchingPenniesGame.evidence P u) ∧
    (π [] 1).toReal ≠ t ∧
    ∃ u : History (Fin 2) (Fin 2), u ≠ [] ∧
      u.length ≤ detcapDepth 2 w 1 (max t (1 - t)) 0 L ∧
      matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp [] (thresholdOpp π t))) u = 1 ∧
      (∀ v : History (Fin 2) (Fin 2), v <+: u → v.length < u.length → (π v 1).toReal ≠ t) ∧
      matchingPenniesGame.evidence P u = w) ∧
  (∃ (P : FiniteSemimeasurePrior 2 2 (Fin 2)) (π : Policy (Fin 2) (Fin 2))
      (t : History (Fin 2) (Fin 2) → ℝ) (δ κ : ℝ) (w : ℝ≥0∞) (L : ℕ),
    (∀ i, 0 < P.weight i ∧ P.weight i < 1) ∧ (∀ i, IsMeasureKernel (P.kernel i)) ∧
    0 < κ ∧ (∀ u, 0 + κ ≤ t u ∧ t u ≤ 1 - 0 - κ) ∧ (∃ u v, t u ≠ t v) ∧
    0 < δ ∧ δ < 1 ∧ 0 < L ∧ δ ^ L ≤ κ / 4 ∧
    (∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.evidence P h →
      matchingPenniesGame.normalizedValue P ρ δ h ≤
        matchingPenniesGame.normalizedValue P π δ h + 0) ∧
    matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp [] (targetOpp π t))) [] = 1 ∧
    0 < w ∧ w < 1 ∧
    (∀ u : History (Fin 2) (Fin 2), [] <+: u →
        u.length ≤ ([] : History (Fin 2) (Fin 2)).length + detcapDepth 2 w 1 (1 - 0 - κ) 0 L →
        matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp [] (targetOpp π t))) u = 1 →
        (∀ v : History (Fin 2) (Fin 2), [] <+: v → v <+: u → v.length < u.length →
          (π v 1).toReal ≠ t v) →
        w ≤ matchingPenniesGame.evidence P u) ∧
    (π [] 1).toReal ≠ t [] ∧
    ∃ u : History (Fin 2) (Fin 2), u ≠ [] ∧
      u.length ≤ detcapDepth 2 w 1 (1 - 0 - κ) 0 L ∧
      matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp [] (targetOpp π t))) u = 1 ∧
      (∀ v : History (Fin 2) (Fin 2), v <+: u → v.length < u.length → (π v 1).toReal ≠ t v) ∧
      matchingPenniesGame.evidence P u = w)

namespace NVA12NV
/-- Why two components are needed: under a point prior on a PURE opponent, evidence takes only the
values `0` and `1`, so a binding dominance constant `0 < w < 1` is impossible with one component. -/
theorem point_pure_evidence_01 (move : History (Fin 2) (Fin 2) → Fin 2)
    (h : History (Fin 2) (Fin 2)) :
    matchingPenniesGame.historyMass (ofPureOpponent move) h = 0 ∨
      matchingPenniesGame.historyMass (ofPureOpponent move) h = 1 := by
  induction h using List.reverseRecOn with
  | nil => right; simp [RewardableZeroCounterGame.historyMass]
  | append_singleton h x ih =>
    rw [RewardableZeroCounterGame.historyMass, List.reverseRecOn_concat]
    rw [← RewardableZeroCounterGame.historyMass]
    rcases ih with h0 | h1
    · left; simp [h0]
    · rw [h1, one_mul]
      split_ifs <;> simp [ofPureOpponent] <;> tauto
end NVA12NV
