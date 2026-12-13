import Library.GrainOfTruth.Games.MergeN

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen

namespace Paper3.General

/-- A finite simultaneous stage game with Player-1 payoffs `u(a,b) ∈ [0,1]` (rational, as rewards in
`Percept` are rational) and NO further structure (no zero-counter columns, no rewardability gap). -/
structure PGame (m n : ℕ) where
  payoff : Fin m → Fin n → ℚ
  payoff_nonneg : ∀ a b, 0 ≤ payoff a b
  payoff_le_one : ∀ a b, payoff a b ≤ 1

namespace PGame
variable {m n : ℕ}

def percept (G : PGame m n) (a : Fin m) (b : Fin n) : Percept (Fin n) := ⟨b, G.payoff a b⟩

noncomputable def historyMass (G : PGame m n) (kernel : FiniteOpponentSemimeasure m n)
    (history : History (Fin m) (Fin n)) : ℝ≥0∞ :=
  List.reverseRecOn (motive := fun _ => ℝ≥0∞) history 1 fun past round mass =>
    mass * if round.2.reward = (G.percept round.1 round.2.observation).reward then
      kernel.moveMass past round.2.observation else 0

noncomputable def evidence (G : PGame m n) {Index : Type*} (prior : FiniteSemimeasurePrior m n Index)
    (history : History (Fin m) (Fin n)) : ℝ≥0∞ :=
  ∑' i, prior.weight i * G.historyMass (prior.kernel i) history

noncomputable def nextMass (G : PGame m n) {Index : Type*} (prior : FiniteSemimeasurePrior m n Index)
    (history : History (Fin m) (Fin n)) (move : Fin n) : ℝ≥0∞ :=
  ∑' i, prior.weight i * G.historyMass (prior.kernel i) history * (prior.kernel i).moveMass history move

noncomputable def predictReal (G : PGame m n) {Index : Type*} (prior : FiniteSemimeasurePrior m n Index)
    (history : History (Fin m) (Fin n)) (move : Fin n) : ℝ :=
  (G.nextMass prior history move / G.evidence prior history).toReal

noncomputable def finiteValue (G : PGame m n) {Index : Type*} (prior : FiniteSemimeasurePrior m n Index)
    (policy : Policy (Fin m) (Fin n)) (discount : ℝ) : ℕ → History (Fin m) (Fin n) → ℝ
  | 0, _ => 0
  | k + 1, history =>
    ∑ action : Fin m, (policy history action).toReal *
      ∑ opp : Fin n, G.predictReal prior history opp *
        ((G.payoff action opp : ℝ) +
          discount * G.finiteValue prior policy discount k (history ++ [(action, G.percept action opp)]))

noncomputable def normalizedValue (G : PGame m n) {Index : Type*} (prior : FiniteSemimeasurePrior m n Index)
    (policy : Policy (Fin m) (Fin n)) (discount : ℝ) (history : History (Fin m) (Fin n)) : ℝ :=
  (1 - discount) * ⨆ k, G.finiteValue prior policy discount k history

noncomputable def pathSum (G : PGame m n) (ν : FiniteOpponentSemimeasure m n) (π : Policy (Fin m) (Fin n))
    (f : History (Fin m) (Fin n) → ℝ) : ℕ → History (Fin m) (Fin n) → ℝ
  | 0, _ => 0
  | k + 1, h => f h + ∑ a : Fin m, ∑ b : Fin n, (π h a).toReal * (ν.moveMass h b).toReal *
      G.pathSum ν π f k (h ++ [(a, G.percept a b)])

def Dominates (G : PGame m n) {Index : Type} (P : FiniteSemimeasurePrior m n Index)
    (ν : FiniteOpponentSemimeasure m n) (w : ℝ≥0∞) : Prop :=
  0 < w ∧ ∀ h : History (Fin m) (Fin n), w * G.historyMass ν h ≤ G.evidence P h

def EpsOptimalOnPath (G : PGame m n) {Index : Type} (P : FiniteSemimeasurePrior m n Index) (δ ε : ℝ)
    (π : Policy (Fin m) (Fin n)) : Prop :=
  ∀ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
    0 < π.historyMass h → 0 < G.evidence P h →
      G.normalizedValue P ρ δ h ≤ G.normalizedValue P π δ h + ε

/-- Actual stage saddle gap `max_a u(a,q) − min_c u(p,c)`. -/
noncomputable def saddleGap [NeZero m] [NeZero n] (G : PGame m n) (π₁ : Policy (Fin m) (Fin n))
    (ν : FiniteOpponentSemimeasure m n) (h : History (Fin m) (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
      (fun a : Fin m => ∑ c : Fin n, (ν.moveMass h c).toReal * (G.payoff a c : ℝ)) -
  Finset.univ.inf' Finset.univ_nonempty
      (fun c : Fin n => ∑ a : Fin m, (π₁ h a).toReal * (G.payoff a c : ℝ))

end PGame
end Paper3.General

open Paper3.General

/-- `G1GENB` (Paper 3 continuation, target G1 for GENERAL finite constant-sum games with the improved b⁻¹ patience constant). Same statement as
`MutualFinStatement` (got-batch34) but over `PGame` — payoffs in `[0,1]` and nothing else — with value,
evidence, dominance, optimality and path sums defined verbatim from the library on this structure.
Column game `G₂` with `G₂.payoff b a = 1 − G.payoff a b`; security certificates at the same `v`;
measure-kernel priors; mutual dominance `w₁, w₂`; on-path `ε_i`-optimality; common `0 ≤ δ < 1`.
Then `E Σ_{t<k} [b·g_t − ε₁ − ε₂]_+² ≤ 2(b² + b⁻¹)·ln(1/(w₁w₂))` at every horizon. -/
def GenMutualBinvStatement : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (G : PGame m n) (G₂ : PGame n m) (v : ℝ) (I₁ I₂ : Type)
    (P₁ : FiniteSemimeasurePrior m n I₁) (P₂ : FiniteSemimeasurePrior n m I₂)
    (π₁ : Policy (Fin m) (Fin n)) (π₂ : Policy (Fin n) (Fin m)) (w₁ w₂ : ℝ≥0∞) (δ ε₁ ε₂ : ℝ),
    (∀ a b, G₂.payoff b a = 1 - G.payoff a b) →
    (∃ p_sec : PMF (Fin m), ∀ b : Fin n, v ≤ ∑ a : Fin m, (p_sec a).toReal * (G.payoff a b : ℝ)) →
    (∃ q_sec : PMF (Fin n), ∀ a : Fin m, 1 - v ≤ ∑ b : Fin n, (q_sec b).toReal * (G₂.payoff b a : ℝ)) →
    (∀ i, IsMeasureKernel (P₁.kernel i)) → (∀ j, IsMeasureKernel (P₂.kernel j)) →
    0 ≤ δ → δ < 1 →
    G.Dominates P₁ (p1AsOppGen π₂) w₁ →
    G₂.Dominates P₂ (p1AsOppGen π₁) w₂ →
    G.EpsOptimalOnPath P₁ δ ε₁ π₁ →
    G₂.EpsOptimalOnPath P₂ δ ε₂ π₂ →
    ∀ k : ℕ, G.pathSum (p1AsOppGen π₂) π₁
        (fun h => (max 0 ((1 - δ) * G.saddleGap π₁ (p1AsOppGen π₂) h - ε₁ - ε₂)) ^ 2) k [] ≤
      2 * ((1 - δ) ^ 2 + 1 / (1 - δ)) * Real.log (1 / (w₁.toReal * w₂.toReal))

namespace G1GenNV
/-- A game OUTSIDE the library class `RewardableZeroCounterGame`: every payoff is `1/2`, so no row has a
zero-payoff counter column. The general statement covers it. -/
def constHalf : PGame 2 2 where
  payoff _ _ := 1 / 2
  payoff_nonneg _ _ := by norm_num
  payoff_le_one _ _ := by norm_num

theorem nv_no_zero_counter : ∀ a b, constHalf.payoff a b ≠ 0 := by
  intro a b; simp [constHalf]
end G1GenNV
