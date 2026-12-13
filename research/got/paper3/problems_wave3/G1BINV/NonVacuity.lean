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
namespace ColGame

/-- The column player's game in its own coordinates (own action `c`, observed row action `a`):
payoff `1 − 1[a = c]` (mismatching pennies). -/
noncomputable def mpCol : RewardableZeroCounterGame 2 2 where
  payoff c a := if c = a then 0 else 1
  payoff_nonneg c a := by split_ifs <;> norm_num
  payoff_le_one c a := by split_ifs <;> norm_num
  counterMove c := c
  counter_zero c := by simp
  counter_best_pos a := ⟨a + 1, by fin_cases a <;> decide⟩
  stageCap := 1 / 2
  stageCap_bound p := by
    have hs : (p 0).toReal + (p 1).toReal = 1 := by
      have := p.tsum_coe
      rw [tsum_fintype, Fin.sum_univ_two] at this
      rw [← ENNReal.toReal_add (PMF.apply_ne_top p 0) (PMF.apply_ne_top p 1), this,
        ENNReal.toReal_one]
    by_cases h0 : (1 : ℝ) / 2 ≤ (p 0).toReal
    · exact ⟨0, by simp [Fin.sum_univ_two]; linarith⟩
    · exact ⟨1, by simp [Fin.sum_univ_two]; linarith⟩
  rewardGap := 1 / 2
  rewardGap_pos := by norm_num
  row_rewardable a := ⟨a + 1, by fin_cases a <;> simp <;> norm_num⟩

theorem mpCol_transpose (a b : Fin 2) :
    mpCol.payoff b a = 1 - matchingPenniesGame.payoff a b := by
  simp only [mpCol, matchingPenniesGame]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

end ColGame

namespace Mutual2NV
open GrainOfTruth.Games.ApproxBoundary
open GrainOfTruth.Games.ApproxBoundary.Aux_target (point_evidence point_predict)
open GrainOfTruth.Games.ZeroSumGen.Aux_target (bellman avg row row_sum)

noncomputable def unif2 : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 => (2 : ℝ≥0∞)⁻¹) (by
    rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

noncomputable def piU : Policy (Fin 2) (Fin 2) := fun _ => unif2

lemma unif2_half (a : Fin 2) : (unif2 a).toReal = 1 / 2 := by
  simp [unif2, ENNReal.toReal_inv]

/-- At `δ = 0`, under the point prior of a fair kernel, every policy has value
`Σ_a ρ(a)·(u(a,0) + u(a,1))/2` in any 2×2 game. -/
lemma value_fair (G : RewardableZeroCounterGame 2 2) (K : FiniteOpponentSemimeasure 2 2)
    (hK : ∀ h b, (K.moveMass h b).toReal = 1 / 2)
    (ρ : Policy (Fin 2) (Fin 2)) (h : History (Fin 2) (Fin 2))
    (he : 0 < G.evidence (pointPriorOf K) h) :
    G.normalizedValue (pointPriorOf K) ρ 0 h =
      ∑ a : Fin 2, (ρ h a).toReal * (((G.payoff a 0 : ℝ) + (G.payoff a 1 : ℝ)) / 2) := by
  have hm : 0 < G.historyMass K h := by simpa [point_evidence] using he
  have hq (b : Fin 2) : G.predictReal (pointPriorOf K) h b = 1 / 2 := by
    rw [point_predict hm, hK]
  rw [bellman ρ le_rfl (by norm_num) h]
  simp only [avg, hq, Fin.sum_univ_two, row]
  ring

lemma fair_kernel (h : History (Fin 2) (Fin 2)) (b : Fin 2) :
    ((p1AsOppGen piU).moveMass h b).toReal = 1 / 2 := by
  simp [p1AsOppGen, piU, unif2_half]

/-- Every hypothesis of `Mutual2BinvStatement` holds for the concrete column game `mpCol`, point priors
on the (fair) true opponents (`w₁ = w₂ = 1`), uniform policies, `δ = ε₁ = ε₂ = 0`. -/
theorem instance_hypotheses :
    (∀ a b, ColGame.mpCol.payoff b a = 1 - matchingPenniesGame.payoff a b) ∧
    DominatesKernelGame matchingPenniesGame (pointPriorOf (p1AsOppGen piU)) (p1AsOppGen piU) 1 ∧
    DominatesKernelGame ColGame.mpCol (pointPriorOf (p1AsOppGen piU)) (p1AsOppGen piU) 1 ∧
    EpsOptimalOnPathGame matchingPenniesGame (pointPriorOf (p1AsOppGen piU)) 0 0 piU ∧
    EpsOptimalOnPathGame ColGame.mpCol (pointPriorOf (p1AsOppGen piU)) 0 0 piU := by
  refine ⟨ColGame.mpCol_transpose, ⟨one_pos, fun h => by simp [point_evidence]⟩,
    ⟨one_pos, fun h => by simp [point_evidence]⟩, fun h ρ _ he => ?_, fun h ρ _ he => ?_⟩
  · rw [value_fair _ _ fair_kernel ρ h he, value_fair _ _ fair_kernel piU h he]
    have hs := row_sum (m := 2) (n := 2) ρ h
    simp only [row, Fin.sum_univ_two] at hs
    simp [Fin.sum_univ_two, matchingPenniesGame, piU, unif2_half]
    linarith
  · rw [value_fair _ _ fair_kernel ρ h he, value_fair _ _ fair_kernel piU h he]
    have hs := row_sum (m := 2) (n := 2) ρ h
    simp only [row, Fin.sum_univ_two] at hs
    simp [Fin.sum_univ_two, ColGame.mpCol, piU, unif2_half]
    linarith

end Mutual2NV
