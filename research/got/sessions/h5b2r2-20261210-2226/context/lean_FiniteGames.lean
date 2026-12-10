/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Library.GrainOfTruth.Core.Computability
public import Library.GrainOfTruth.Core.Prior
public import Library.GrainOfTruth.Games.PrefixFreeUTM
public import Library.GrainOfTruth.Semimeasure.InitialBayes

/-! # T3+ Axis 2: Uniform Impossibility for Finite `m × n` Games on Every Prefix-Free UTM

Promoted from verified TARGET-019 (gate PASS SUBSTANTIVE, 1909 declarations, standard axioms only;
sprint 20261205-1757; paper session `research/drafts/T3/20261205-1402`).

Generalizes `Games.UTM.t3_utm_proof` from 2×2 `Antagonistic2x2Game` to finite simultaneous-move
`RewardableZeroCounterGame m n` (zero-payoff counter column for each row, with a positive best
response, and row rewardability strictly above a mixed stage cap). The prior ranges over every
axiomatic prefix-free machine `U : FinitePrefixFreeUTM m n`. The deviating comparator `ρ` is
computable. Non-vacuity uses 3×3 Rock–Paper–Scissors with a concrete reachable loss and an exact
Bellman-optimal (non-computable) policy.

The new ingredient over the 2×2 proof is the certified-support reward pair: at each aligned node the
opponent maximizes payoff over the computably certified support of `π` and all columns. Every other
row is treated as a deviation, and small discounts are handled at the marker itself.

Main results: `t3_finite_proof`, `t3_finite_non_vacuity`.
-/

@[expose] public section

namespace GrainOfTruth.Games.Finite

open Filter
open scoped ENNReal Topology BigOperators
open GrainOfTruth

/-- Simultaneous-move finite-action opponent semimeasure.
Missing mass `1 - ∑ b, moveMass h b` is termination with zero reward; move probabilities depend
only on the completed history (no spying on Player 1's current action). -/
structure FiniteOpponentSemimeasure (m n : ℕ) where
  moveMass : History (Fin m) (Fin n) → Fin n → ℝ≥0∞
  mass_le_one : ∀ history, (∑ b : Fin n, moveMass history b) ≤ 1

/-- Countable mixture prior over finite-action opponent semimeasures. -/
structure FiniteSemimeasurePrior (m n : ℕ) (Index : Type*) where
  kernel : Index → FiniteOpponentSemimeasure m n
  weight : Index → ℝ≥0∞
  total_le_one : ∑' i, weight i ≤ 1

/-- Axiomatic prefix-free universal machine for `Fin m × Fin n` simultaneous games. -/
structure FinitePrefixFreeUTM (m n : ℕ) where
  /-- Prefix-free set of valid binary program strings. -/
  dom : Set (List Bool)
  /-- Prefix-freeness: no valid program is a proper prefix of another. -/
  prefixFree : ∀ p ∈ dom, ∀ q ∈ dom, p <+: q → p = q
  /-- Partial move computed by program `p` on an encoded history (`Part.none` = divergence). -/
  eval : List Bool → EncodedHistory (Fin m) (Fin n) →. Fin n
  /-- Universality: every computable pure opponent is computed by some valid program. -/
  universal : ∀ move : EncodedHistory (Fin m) (Fin n) → Fin n,
    _root_.Computable move →
    ∃ p ∈ dom, ∀ u : EncodedHistory (Fin m) (Fin n), eval p u = Part.some (move u)
  /-- Prefix-compiler invariance (s-m-n): for every computable history preprocessor `f`, there is
      a fixed prefix `q` such that `q ++ p` stays in `dom` and runs `p` on `f u`. -/
  prefixCompile :
    ∀ f : EncodedHistory (Fin m) (Fin n) → EncodedHistory (Fin m) (Fin n),
      _root_.Computable f →
      ∃ q : List Bool, ∀ p ∈ dom,
        q ++ p ∈ dom ∧ ∀ u : EncodedHistory (Fin m) (Fin n), eval (q ++ p) u = eval p (f u)

/-- Opponent semimeasure kernel induced by a binary program `p` of `U` (divergence = zero mass). -/
noncomputable def utmKernel {m n : ℕ} (U : FinitePrefixFreeUTM m n) (p : List Bool) :
    FiniteOpponentSemimeasure m n where
  moveMass history move := by
    classical
    exact if move ∈ U.eval p history.encode then 1 else 0
  mass_le_one history := by
    classical
    rcases Part.eq_none_or_eq_some (U.eval p history.encode) with hnone | ⟨b, hsome⟩
    · simp [hnone]
    · simp [hsome]

/-- Prefix weight `2^(-|p|)` on `dom`, and `0` outside `dom`. -/
noncomputable def prefixWeight (dom : Set (List Bool)) (p : List Bool) : ℝ≥0∞ := by
  classical
  exact if p ∈ dom then ((2 : ℝ≥0∞) ^ p.length)⁻¹ else 0

/-- Kraft's inequality certificate for `dom`. -/
def PrefixFreeKraft (dom : Set (List Bool)) : Prop :=
  ∑' p : List Bool, prefixWeight dom p ≤ 1

/-- Canonical prefix-weighted opponent semimeasure prior induced by `U`. -/
noncomputable def utmPrior {m n : ℕ} (U : FinitePrefixFreeUTM m n)
    (kraft : PrefixFreeKraft U.dom) : FiniteSemimeasurePrior m n (List Bool) where
  kernel := utmKernel U
  weight := prefixWeight U.dom
  total_le_one := kraft

/-- Computability of the prior weights over binary strings. -/
def HasComputableWeights {m n : ℕ} (prior : FiniteSemimeasurePrior m n (List Bool)) : Prop :=
  ∃ weights : List Bool → RationalCode, _root_.Computable weights ∧
    ∀ p, ((weights p).value : ℝ) = (prior.weight p).toReal

/-- Finite `m × n` simultaneous-move game with zero-counter columns and row rewardability
strictly above a mixed stage-payoff cap `stageCap`. -/
structure RewardableZeroCounterGame (m n : ℕ) where
  /-- Stage payoff `u(a, b) ∈ [0, 1]` for Player 1. -/
  payoff : Fin m → Fin n → ℚ
  payoff_nonneg : ∀ a b, 0 ≤ payoff a b
  payoff_le_one : ∀ a b, payoff a b ≤ 1
  /-- Selected zero-payoff counter-column for each pure row. -/
  counterMove : Fin m → Fin n
  counter_zero : ∀ a, payoff a (counterMove a) = 0
  /-- Every counter-column admits a strictly positive best response. -/
  counter_best_pos : ∀ a, ∃ r : Fin m, 0 < payoff r (counterMove a)
  /-- Upper bound on the mixed maximin value `v`. -/
  stageCap : ℝ
  stageCap_bound : ∀ p : PMF (Fin m), ∃ b : Fin n,
    (∑ a : Fin m, (p a).toReal * (payoff a b : ℝ)) ≤ stageCap
  /-- Strict rewardability gap `γ > 0`: every row can earn at least `stageCap + γ`. -/
  rewardGap : ℝ
  rewardGap_pos : 0 < rewardGap
  row_rewardable : ∀ a : Fin m, ∃ b : Fin n, stageCap + rewardGap ≤ (payoff a b : ℝ)

namespace RewardableZeroCounterGame

/-- Percept observed by Player 1 after simultaneous actions `(a, b)`. -/
def percept {m n : ℕ} (G : RewardableZeroCounterGame m n) (a : Fin m) (b : Fin n) :
    Percept (Fin n) :=
  ⟨b, G.payoff a b⟩

/-- History likelihood of an opponent semimeasure under `G`'s payoff consistency rule. -/
noncomputable def historyMass {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (kernel : FiniteOpponentSemimeasure m n) (history : History (Fin m) (Fin n)) : ℝ≥0∞ :=
  List.reverseRecOn (motive := fun _ => ℝ≥0∞) history 1 fun past round mass =>
    mass * if round.2.reward = (G.percept round.1 round.2.observation).reward then
      kernel.moveMass past round.2.observation else 0

/-- Mixture evidence of `history` under `prior` in `G`. -/
noncomputable def evidence {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type*}
    (prior : FiniteSemimeasurePrior m n Index) (history : History (Fin m) (Fin n)) : ℝ≥0∞ :=
  ∑' i, prior.weight i * G.historyMass (prior.kernel i) history

/-- Mixture predictive mass of next opponent move `move` after `history` in `G`. -/
noncomputable def nextMass {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type*}
    (prior : FiniteSemimeasurePrior m n Index) (history : History (Fin m) (Fin n))
    (move : Fin n) : ℝ≥0∞ :=
  ∑' i, prior.weight i * G.historyMass (prior.kernel i) history *
    (prior.kernel i).moveMass history move

/-- Posterior predictive probability of next opponent move `move` in `G`. -/
noncomputable def predictReal {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type*}
    (prior : FiniteSemimeasurePrior m n Index) (history : History (Fin m) (Fin n))
    (move : Fin n) : ℝ :=
  (G.nextMass prior history move / G.evidence prior history).toReal

/-- Unnormalized finite-horizon discounted value of `policy` in `G` under `prior`. -/
noncomputable def finiteValue {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type*}
    (prior : FiniteSemimeasurePrior m n Index) (policy : Policy (Fin m) (Fin n)) (discount : ℝ) :
    ℕ → History (Fin m) (Fin n) → ℝ
  | 0, _ => 0
  | k + 1, history =>
    ∑ action : Fin m, (policy history action).toReal *
      ∑ opp : Fin n, G.predictReal prior history opp *
        ((G.payoff action opp : ℝ) +
          discount * G.finiteValue prior policy discount k
            (history ++ [(action, G.percept action opp)]))

/-- Unnormalized infinite-horizon discounted value of `policy` in `G` under `prior`. -/
noncomputable def discountedValue {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type*}
    (prior : FiniteSemimeasurePrior m n Index) (policy : Policy (Fin m) (Fin n))
    (discount : ℝ) (history : History (Fin m) (Fin n)) : ℝ :=
  ⨆ k, G.finiteValue prior policy discount k history

/-- Normalized discounted value `(1 - δ) * V`. -/
noncomputable def normalizedValue {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type*}
    (prior : FiniteSemimeasurePrior m n Index) (policy : Policy (Fin m) (Fin n))
    (discount : ℝ) (history : History (Fin m) (Fin n)) : ℝ :=
  (1 - discount) * G.discountedValue prior policy discount history

end RewardableZeroCounterGame

/-- Standard 3×3 Rock–Paper–Scissors payoff matrix: win = 1, tie = 1/2, loss = 0.
`0 = Rock`, `1 = Paper`, `2 = Scissors`. -/
def rpsPayoff (a b : Fin 3) : ℚ :=
  if a = b then 1 / 2
  else if (a.val + 2) % 3 = b.val then 1
  else 0

/-- Pure constant Rock policy (`0 : Fin 3`). -/
noncomputable def playRock : Policy (Fin 3) (Fin 3) := fun _ => PMF.pure 0

/-- Pure constant Paper policy (`1 : Fin 3`). -/
noncomputable def playPaper : Policy (Fin 3) (Fin 3) := fun _ => PMF.pure 1

/-- Non-vacuity and sharpness on 3×3 Rock–Paper–Scissors:
1. A concrete `FinitePrefixFreeUTM 3 3` with computable weights exists.
2. Standard 3×3 RPS instantiates `RewardableZeroCounterGame 3 3` with `stageCap = 1/2`,
   `rewardGap = 1/2`.
3. Concrete triggered loss: `playRock` and `playPaper` are computable, and at some nonempty
   reachable history `playPaper` beats `playRock` by more than `1/4` at `δ = 0`.
4. Sharpness in `π.Computable`: for every `δ ∈ [0, 1)`, an exact Bellman-optimal (non-computable)
   policy `πStar` exists with zero regret at every history. -/
def T3FiniteNonVacuityStatement : Prop :=
  ∃ (U : FinitePrefixFreeUTM 3 3) (kraft : PrefixFreeKraft U.dom)
      (G : RewardableZeroCounterGame 3 3),
    let P := utmPrior U kraft
    HasComputableWeights P ∧
    G.payoff = rpsPayoff ∧
    G.stageCap = 1 / 2 ∧
    G.rewardGap = 1 / 2 ∧
    playRock.Computable ∧
    playPaper.Computable ∧
    (∃ h : History (Fin 3) (Fin 3),
      0 < h.length ∧ 0 < playRock.historyMass h ∧ 0 < G.evidence P h ∧
      G.normalizedValue P playRock 0 h + 1 / 4 < G.normalizedValue P playPaper 0 h) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      ∃ πStar : Policy (Fin 3) (Fin 3),
        ∀ (h : History (Fin 3) (Fin 3)) (ρ : Policy (Fin 3) (Fin 3)),
          G.normalizedValue P ρ δ h ≤ G.normalizedValue P πStar δ h)

/-- Uniform loss for every computable randomized policy in every `RewardableZeroCounterGame m n`
under EVERY axiomatic prefix-free universal prior, witnessed by a computable deviating policy. -/
def T3FiniteStatement : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (U : FinitePrefixFreeUTM m n),
    ∃ kraft : PrefixFreeKraft U.dom,
      let P := utmPrior U kraft
      ∀ G : RewardableZeroCounterGame m n,
        ∃ ε : ℝ, 0 < ε ∧
          ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
            ∀ π : Policy (Fin m) (Fin n), π.Computable →
              ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
                ρ.Computable ∧
                0 < π.historyMass h ∧ 0 < G.evidence P h ∧
                G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h


abbrev Enc (m n : ℕ) := EncodedHistory (Fin m) (Fin n)

/-! ## Section 1: Kraft's inequality, finite-game likelihood, and mixture value foundations -/

theorem prefixFree_kraft {m n : ℕ} (U : FinitePrefixFreeUTM m n) : PrefixFreeKraft U.dom := by
  unfold PrefixFreeKraft
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h := Games.UTM.prefixFree_finset_sum_le_one U.dom U.prefixFree s
  have heq : ∀ p : List Bool, prefixWeight U.dom p = Games.UTM.solomonoffWeight U.dom p := by
    intro p
    unfold prefixWeight Games.UTM.solomonoffWeight
    classical
    split_ifs <;> rfl
  simpa [heq] using h

noncomputable def finiteChild {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (h : History (Fin m) (Fin n)) (a : Fin m) (b : Fin n) : History (Fin m) (Fin n) :=
  h ++ [(a, G.percept a b)]

theorem ofPureOpponent_mass_le_one {m n : ℕ} (move : History (Fin m) (Fin n) → Fin n)
    (h : History (Fin m) (Fin n)) :
    (∑ b : Fin n, (if b = move h then (1 : ℝ≥0∞) else 0)) ≤ 1 := by
  simp

noncomputable def ofPureOpponent {m n : ℕ} (move : History (Fin m) (Fin n) → Fin n) :
    FiniteOpponentSemimeasure m n where
  moveMass h b := if b = move h then 1 else 0
  mass_le_one h := ofPureOpponent_mass_le_one move h

noncomputable def evidenceReal {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type*}
    (P : FiniteSemimeasurePrior m n Index) (h : History (Fin m) (Fin n)) : ℝ :=
  (G.evidence P h).toReal

noncomputable def stageReward {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (π : Policy (Fin m) (Fin n)) (h : History (Fin m) (Fin n)) (b : Fin n) : ℝ :=
  ∑ a : Fin m, (π h a).toReal * (G.payoff a b : ℝ)

noncomputable def componentFinite {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (K : FiniteOpponentSemimeasure m n) (π : Policy (Fin m) (Fin n)) (δ : ℝ) :
    ℕ → History (Fin m) (Fin n) → ℝ
  | 0, _ => 0
  | N + 1, h =>
    ∑ a : Fin m, (π h a).toReal * ∑ b : Fin n, (K.moveMass h b).toReal *
      ((G.payoff a b : ℝ) + δ * componentFinite G K π δ N (finiteChild G h a b))

noncomputable def replayValue {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (move : History (Fin m) (Fin n) → Fin n) (σ : Policy (Fin m) (Fin n))
    (δ : ℝ) (N : ℕ) (h : History (Fin m) (Fin n)) : ℝ :=
  (1 - δ) * componentFinite G (ofPureOpponent move) σ δ N h

theorem utmKernel_historyMass_zero_or_one {m n : ℕ} (U : FinitePrefixFreeUTM m n)
    (G : RewardableZeroCounterGame m n) (p : List Bool) (h : History (Fin m) (Fin n)) :
    G.historyMass (utmKernel U p) h = 0 ∨ G.historyMass (utmKernel U p) h = 1 := by
  classical
  induction h using List.reverseRecOn with
  | nil => simp [RewardableZeroCounterGame.historyMass]
  | append_singleton past round ih =>
    simp only [RewardableZeroCounterGame.historyMass, List.reverseRecOn_concat]
    change G.historyMass (utmKernel U p) past * _ = 0 ∨
      G.historyMass (utmKernel U p) past * _ = 1
    rcases ih with hz | ho
    · simp [hz]
    · rw [ho, one_mul]
      split
      · simp only [utmKernel]
        split <;> simp
      · simp

theorem finite_historyMass_le_one {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (K : FiniteOpponentSemimeasure m n) (h : History (Fin m) (Fin n)) :
    G.historyMass K h ≤ 1 := by
  induction h using List.reverseRecOn with
  | nil => simp [RewardableZeroCounterGame.historyMass]
  | append_singleton past round ih =>
    have moveMass_le_one : K.moveMass past round.2.observation ≤ 1 :=
      (Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_univ round.2.observation)).trans (K.mass_le_one past)
    rw [RewardableZeroCounterGame.historyMass, List.reverseRecOn_concat]
    change G.historyMass K past * _ ≤ 1
    split
    · exact (mul_le_of_le_one_right' moveMass_le_one).trans ih
    · simp

theorem finite_evidence_le_one {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type*}
    (P : FiniteSemimeasurePrior m n Index) (h : History (Fin m) (Fin n)) :
    G.evidence P h ≤ 1 := by
  have historyMass_le_one (K : FiniteOpponentSemimeasure m n) : G.historyMass K h ≤ 1 := by
    induction h using List.reverseRecOn with
    | nil => simp [RewardableZeroCounterGame.historyMass]
    | append_singleton past round ih =>
      have moveMass_le_one : K.moveMass past round.2.observation ≤ 1 :=
        (Finset.single_le_sum (fun _ _ => zero_le)
          (Finset.mem_univ round.2.observation)).trans (K.mass_le_one past)
      rw [RewardableZeroCounterGame.historyMass, List.reverseRecOn_concat]
      change G.historyMass K past * _ ≤ 1
      split
      · exact (mul_le_of_le_one_right' moveMass_le_one).trans ih
      · simp
  unfold RewardableZeroCounterGame.evidence
  exact (tsum_le_tsum fun i => mul_le_of_le_one_right'
    (historyMass_le_one (P.kernel i))).trans P.total_le_one

theorem utmPrior_covers {m n : ℕ} (U : FinitePrefixFreeUTM m n)
    (kraft : PrefixFreeKraft U.dom) (select : Enc m n → Fin n)
    (hselect : _root_.Computable select) :
    ∃ p ∈ U.dom,
      (utmPrior U kraft).kernel p = ofPureOpponent (fun h => select h.encode) ∧
      0 < (utmPrior U kraft).weight p := by
  obtain ⟨p, hp, heval⟩ := U.universal select hselect
  refine ⟨p, hp, ?_, ?_⟩
  · dsimp only [utmPrior]
    unfold utmKernel ofPureOpponent
    congr 1
    funext h b
    classical
    simp [heval]
  · classical
    simp only [utmPrior, prefixWeight, hp, ↓reduceIte]
    exact ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (by simp))

theorem finite_evidence_step {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type*}
    (P : FiniteSemimeasurePrior m n Index) (h : History (Fin m) (Fin n)) (a : Fin m) :
    (∀ b : Fin n, evidenceReal G P h * G.predictReal P h b =
      evidenceReal G P (finiteChild G h a b)) ∧
      (∑ b : Fin n, evidenceReal G P (finiteChild G h a b)) ≤ evidenceReal G P h := by
  have hchild (b : Fin n) : G.evidence P (finiteChild G h a b) = G.nextMass P h b := by
    unfold RewardableZeroCounterGame.evidence RewardableZeroCounterGame.nextMass
    refine tsum_congr fun i => ?_
    simp [finiteChild, RewardableZeroCounterGame.historyMass,
      RewardableZeroCounterGame.percept, mul_assoc]
  have hmul : ∀ b : Fin n, evidenceReal G P h * G.predictReal P h b =
      evidenceReal G P (finiteChild G h a b) := by
    intro b
    unfold evidenceReal RewardableZeroCounterGame.predictReal
    rw [hchild b]
    by_cases hz : G.evidence P h = 0
    · have hnb : G.nextMass P h b = 0 := by
        apply le_antisymm _ bot_le
        have hle : G.nextMass P h b ≤ G.evidence P h := by
          unfold RewardableZeroCounterGame.nextMass RewardableZeroCounterGame.evidence
          refine tsum_le_tsum fun i => ?_
          have hm : (P.kernel i).moveMass h b ≤ 1 :=
            (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans
              ((P.kernel i).mass_le_one h)
          exact mul_le_of_le_one_right' hm
        exact hle.trans_eq hz
      simp [hz, hnb]
    · have hne_top : G.evidence P h ≠ ⊤ :=
        ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne
      rw [← ENNReal.toReal_mul, ENNReal.mul_div_cancel hz hne_top]
  refine ⟨hmul, ?_⟩
  have hsum : (∑ b : Fin n, evidenceReal G P (finiteChild G h a b)) =
      evidenceReal G P h * ∑ b : Fin n, G.predictReal P h b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => (hmul b).symm
  rw [hsum]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (by
    have hmass : (∑ b : Fin n, G.nextMass P h b) ≤ G.evidence P h := by
      unfold RewardableZeroCounterGame.nextMass RewardableZeroCounterGame.evidence
      calc
        _ = ∑' b : Fin n, ∑' i, P.weight i * G.historyMass (P.kernel i) h *
            (P.kernel i).moveMass h b := by rw [tsum_fintype]
        _ = ∑' i, ∑' b : Fin n, P.weight i * G.historyMass (P.kernel i) h *
            (P.kernel i).moveMass h b := tsum_comm
        _ ≤ _ := by
          apply tsum_le_tsum
          intro i
          dsimp only
          rw [tsum_fintype, ← Finset.mul_sum]
          exact mul_le_of_le_one_right' ((P.kernel i).mass_le_one h)
    by_cases hz : G.evidence P h = 0
    · have hb (b : Fin n) : G.nextMass P h b = 0 := by
        apply le_antisymm _ bot_le
        exact (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans
          (hmass.trans_eq hz)
      simp [RewardableZeroCounterGame.predictReal, hb, hz]
    · have ht : G.evidence P h ≠ ⊤ :=
        ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne
      have hquot : (∑ b : Fin n, G.nextMass P h b / G.evidence P h) ≤ 1 := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← div_eq_mul_inv]
        exact (ENNReal.div_le_iff hz ht).2 (by simpa using hmass)
      have hfinite (b : Fin n) : G.nextMass P h b / G.evidence P h ≠ ⊤ := by
        have hb : G.nextMass P h b / G.evidence P h ≤ 1 :=
          (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans hquot
        exact (hb.trans_lt ENNReal.one_lt_top).ne
      unfold RewardableZeroCounterGame.predictReal
      rw [← ENNReal.toReal_sum (fun b _ => hfinite b)]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hquot).trans_eq ENNReal.toReal_one)

theorem finite_predictReal_sum_le {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type*}
    (P : FiniteSemimeasurePrior m n Index) (h : History (Fin m) (Fin n)) :
    (∑ b : Fin n, G.predictReal P h b) ≤ 1 := by
  have hmass : (∑ b : Fin n, G.nextMass P h b) ≤ G.evidence P h := by
    unfold RewardableZeroCounterGame.nextMass RewardableZeroCounterGame.evidence
    calc
      _ = ∑' b : Fin n, ∑' i, P.weight i * G.historyMass (P.kernel i) h *
          (P.kernel i).moveMass h b := by rw [tsum_fintype]
      _ = ∑' i, ∑' b : Fin n, P.weight i * G.historyMass (P.kernel i) h *
          (P.kernel i).moveMass h b := tsum_comm
      _ ≤ _ := by
        apply tsum_le_tsum
        intro i
        dsimp only
        rw [tsum_fintype, ← Finset.mul_sum]
        exact mul_le_of_le_one_right' ((P.kernel i).mass_le_one h)
  by_cases hz : G.evidence P h = 0
  · have hb (b : Fin n) : G.nextMass P h b = 0 := by
      apply le_antisymm _ bot_le
      exact (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans
        (hmass.trans_eq hz)
    simp [RewardableZeroCounterGame.predictReal, hb, hz]
  by_cases ht : G.evidence P h = ⊤
  · simp [RewardableZeroCounterGame.predictReal, ht]
  have hquot : (∑ b : Fin n, G.nextMass P h b / G.evidence P h) ≤ 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    exact (ENNReal.div_le_iff hz ht).2 (by simpa using hmass)
  have hfinite (b : Fin n) : G.nextMass P h b / G.evidence P h ≠ ⊤ := by
    have hb : G.nextMass P h b / G.evidence P h ≤ 1 :=
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans hquot
    exact (hb.trans_lt ENNReal.one_lt_top).ne
  unfold RewardableZeroCounterGame.predictReal
  rw [← ENNReal.toReal_sum (fun b _ => hfinite b)]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hquot).trans_eq ENNReal.toReal_one

theorem finite_value_bounds {m n : ℕ} [NeZero m] [NeZero n] (G : RewardableZeroCounterGame m n)
    {Index : Type*} (P : FiniteSemimeasurePrior m n Index) (π : Policy (Fin m) (Fin n))
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    (∀ N h, 0 ≤ G.finiteValue P π δ N h) ∧
    (∀ h, Monotone (fun N => G.finiteValue P π δ N h)) ∧
    (∀ N h, G.finiteValue P π δ N h ≤ (1 - δ)⁻¹) := by
  have hnonneg : ∀ N h, 0 ≤ G.finiteValue P π δ N h := by
    intro N
    induction N with
    | zero => intro _; simp [RewardableZeroCounterGame.finiteValue]
    | succ N ih =>
      intro h
      rw [RewardableZeroCounterGame.finiteValue]
      refine Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg ?_
      refine Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg ?_
      exact add_nonneg (by exact_mod_cast G.payoff_nonneg a b) (mul_nonneg hδ (ih _))
  have hstep : ∀ N h, G.finiteValue P π δ N h ≤ G.finiteValue P π δ (N + 1) h := by
    intro N
    induction N with
    | zero => intro h; exact hnonneg 1 h
    | succ N ih =>
      intro h
      rw [RewardableZeroCounterGame.finiteValue, RewardableZeroCounterGame.finiteValue]
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) hδ)
  have hmono : ∀ h, Monotone (fun N => G.finiteValue P π δ N h) := fun h =>
    monotone_nat_of_le_succ fun N => hstep N h
  have hdiscount : 0 < 1 - δ := sub_pos.mpr hδ1
  have hbound : 0 ≤ (1 - δ)⁻¹ := inv_nonneg.mpr hdiscount.le
  have hfixed : 1 + δ * (1 - δ)⁻¹ = (1 - δ)⁻¹ := by
    field_simp [hdiscount.ne']
    ring
  have hle : ∀ N h, G.finiteValue P π δ N h ≤ (1 - δ)⁻¹ := by
    intro N
    induction N with
    | zero => intro _; simpa [RewardableZeroCounterGame.finiteValue] using hbound
    | succ N ih =>
      intro h
      rw [RewardableZeroCounterGame.finiteValue]
      have hpsum : (∑ a : Fin m, (π h a).toReal) = 1 := by
        rw [← ENNReal.toReal_sum (fun a _ => (π h).apply_ne_top a)]
        simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (π h).tsum_coe
      calc
        _ ≤ ∑ a : Fin m, (π h a).toReal * (1 - δ)⁻¹ := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          calc
            _ ≤ ∑ b : Fin n, G.predictReal P h b * (1 - δ)⁻¹ := by
              refine Finset.sum_le_sum fun b _ =>
                mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have hp1 : (G.payoff a b : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one a b
              have hnext : δ * G.finiteValue P π δ N (h ++ [(a, G.percept a b)]) ≤
                  δ * (1 - δ)⁻¹ :=
                mul_le_mul_of_nonneg_left (ih (h ++ [(a, G.percept a b)])) hδ
              linarith
            _ = (∑ b : Fin n, G.predictReal P h b) * (1 - δ)⁻¹ := by rw [Finset.sum_mul]
            _ ≤ 1 * (1 - δ)⁻¹ :=
              mul_le_mul_of_nonneg_right (finite_predictReal_sum_le G P h) hbound
            _ = (1 - δ)⁻¹ := one_mul _
        _ = (∑ a : Fin m, (π h a).toReal) * (1 - δ)⁻¹ := by rw [Finset.sum_mul]
        _ = (1 - δ)⁻¹ := by rw [hpsum, one_mul]
  exact ⟨hnonneg, hmono, hle⟩

theorem component_finite_bound {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (K : FiniteOpponentSemimeasure m n) (π : Policy (Fin m) (Fin n))
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (N : ℕ) (h : History (Fin m) (Fin n)) :
    0 ≤ componentFinite G K π δ N h ∧ componentFinite G K π δ N h ≤ (1 - δ)⁻¹ := by
  have hdiscount : 0 < 1 - δ := sub_pos.mpr hδ1
  have hbound : 0 ≤ (1 - δ)⁻¹ := inv_nonneg.mpr hdiscount.le
  have hfixed : 1 + δ * (1 - δ)⁻¹ = (1 - δ)⁻¹ := by
    field_simp [hdiscount.ne']
    ring
  induction N generalizing h with
  | zero => simpa [componentFinite] using hbound
  | succ N ih =>
    rw [componentFinite]
    constructor
    · refine Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg ?_
      refine Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg ?_
      have hpayoff : (0 : ℝ) ≤ (G.payoff a b : ℝ) := by
        exact_mod_cast G.payoff_nonneg a b
      exact add_nonneg hpayoff (mul_nonneg hδ (ih _).1)
    · have hkernel : (∑ b : Fin n, (K.moveMass h b).toReal) ≤ 1 := by
        have hfinite (b : Fin n) : K.moveMass h b ≠ ⊤ := by
          have hmass : K.moveMass h b ≤ 1 :=
            (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans
              (K.mass_le_one h)
          exact (hmass.trans_lt ENNReal.one_lt_top).ne
        rw [← ENNReal.toReal_sum (fun b _ => hfinite b), ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (K.mass_le_one h)
      have hpolicy : (∑ a : Fin m, (π h a).toReal) = 1 := by
        have htotal : (∑ a : Fin m, π h a) = 1 := by
          simpa only [tsum_fintype] using (π h).tsum_coe
        rw [← ENNReal.toReal_sum (fun a _ => (π h).apply_ne_top a), htotal,
          ENNReal.toReal_one]
      calc
        _ ≤ ∑ a : Fin m, (π h a).toReal * (1 - δ)⁻¹ := by
          refine Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          calc
            _ ≤ ∑ b : Fin n, (K.moveMass h b).toReal * (1 - δ)⁻¹ := by
              refine Finset.sum_le_sum fun b _ =>
                mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have hpayoff : (G.payoff a b : ℝ) ≤ 1 := by
                exact_mod_cast G.payoff_le_one a b
              exact (add_le_add hpayoff (mul_le_mul_of_nonneg_left (ih _).2 hδ)).trans_eq hfixed
            _ = (∑ b : Fin n, (K.moveMass h b).toReal) * (1 - δ)⁻¹ := by
              rw [Finset.sum_mul]
            _ ≤ (1 - δ)⁻¹ := by
              simpa only [one_mul] using mul_le_mul_of_nonneg_right hkernel hbound
        _ = (1 - δ)⁻¹ := by rw [← Finset.sum_mul, hpolicy, one_mul]

theorem weighted_finiteValue_eq {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type*}
    (P : FiniteSemimeasurePrior m n Index) (π : Policy (Fin m) (Fin n))
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (N : ℕ) (h : History (Fin m) (Fin n)) :
    HasSum (fun i => (P.weight i * G.historyMass (P.kernel i) h).toReal *
        componentFinite G (P.kernel i) π δ N h)
      (evidenceReal G P h * G.finiteValue P π δ N h) := by
  have _ : 0 ≤ δ ∧ δ < 1 := ⟨hδ, hδ1⟩
  have evidence_ne_top (u : History (Fin m) (Fin n)) : G.evidence P u ≠ ⊤ :=
    ((finite_evidence_le_one G P u).trans_lt ENNReal.one_lt_top).ne
  have evidence_sum (u : History (Fin m) (Fin n)) :
      HasSum (fun i => (P.weight i * G.historyMass (P.kernel i) u).toReal)
        (evidenceReal G P u) := by
    change HasSum _ (∑' i, P.weight i * G.historyMass (P.kernel i) u).toReal
    rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top (evidence_ne_top u))]
    exact ENNReal.hasSum_toReal (evidence_ne_top u)
  have mass_child (K : FiniteOpponentSemimeasure m n) (u : History (Fin m) (Fin n))
      (a : Fin m) (b : Fin n) :
      G.historyMass K (finiteChild G u a b) = G.historyMass K u * K.moveMass u b := by
    simp [finiteChild, RewardableZeroCounterGame.historyMass, RewardableZeroCounterGame.percept]
  have predict_mul (u : History (Fin m) (Fin n)) (a : Fin m) (b : Fin n) :
      evidenceReal G P u * G.predictReal P u b = evidenceReal G P (finiteChild G u a b) := by
    have hchild : G.evidence P (finiteChild G u a b) = G.nextMass P u b := by
      simp only [RewardableZeroCounterGame.evidence, RewardableZeroCounterGame.nextMass,
        mass_child, mul_assoc]
    rw [evidenceReal, evidenceReal, hchild, RewardableZeroCounterGame.predictReal,
      ← ENNReal.toReal_mul, mul_comm]
    by_cases hz : G.evidence P u = 0
    · have hle : G.nextMass P u b ≤ G.evidence P u := by
        apply tsum_le_tsum
        intro i
        exact mul_le_of_le_one_right' ((Finset.single_le_sum (fun _ _ => zero_le)
          (Finset.mem_univ b)).trans ((P.kernel i).mass_le_one u))
      have hn : G.nextMass P u b = 0 := le_antisymm (hz ▸ hle) bot_le
      simp [hz, hn]
    · rw [ENNReal.div_mul_cancel hz (evidence_ne_top u)]
  induction N generalizing h with
  | zero => simp [componentFinite, RewardableZeroCounterGame.finiteValue]
  | succ N ih =>
    let u (a : Fin m) (b : Fin n) := finiteChild G h a b
    let w (a : Fin m) (b : Fin n) (i : Index) :=
      (P.weight i * G.historyMass (P.kernel i) (u a b)).toReal
    have step (a : Fin m) (b : Fin n) :
        HasSum (fun i => w a b i *
          ((G.payoff a b : ℝ) + δ * componentFinite G (P.kernel i) π δ N (u a b)))
          (evidenceReal G P (u a b) *
            ((G.payoff a b : ℝ) + δ * G.finiteValue P π δ N (u a b))) := by
      convert ((evidence_sum (u a b)).mul_right (G.payoff a b : ℝ)).add
        ((ih (u a b)).mul_left δ) using 1
      · funext i
        dsimp [w]
        ring
      · ring
    have action (a : Fin m) :
        HasSum (fun i => (π h a).toReal * ∑ b : Fin n, w a b i *
          ((G.payoff a b : ℝ) + δ * componentFinite G (P.kernel i) π δ N (u a b)))
          ((π h a).toReal * ∑ b : Fin n, evidenceReal G P (u a b) *
            ((G.payoff a b : ℝ) + δ * G.finiteValue P π δ N (u a b))) :=
      (hasSum_sum fun b (_ : b ∈ (Finset.univ : Finset (Fin n))) => step a b).mul_left _
    convert (hasSum_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin m))) => action a) using 1
    · funext i
      simp only [componentFinite]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      rw [← mul_assoc]
      simp only [w, u, mass_child, ENNReal.toReal_mul, mul_assoc]
    · simp only [RewardableZeroCounterGame.finiteValue]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      rw [← mul_assoc, predict_mul h a b]
      rfl

theorem finite_policy_toReal_sum {m n : ℕ} (π : Policy (Fin m) (Fin n))
    (h : History (Fin m) (Fin n)) : ∑ a : Fin m, (π h a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => (π h).apply_ne_top a)]
  simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (π h).tsum_coe

theorem finite_to_infinite_window {m n : ℕ} [NeZero m] [NeZero n]
    (G : RewardableZeroCounterGame m n) {Index : Type*} (P : FiniteSemimeasurePrior m n Index)
    (σ : Policy (Fin m) (Fin n)) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (N : ℕ) (h : History (Fin m) (Fin n)) :
    let F := (1 - δ) * G.finiteValue P σ δ N h
    F ≤ G.normalizedValue P σ δ h ∧ G.normalizedValue P σ δ h ≤ F + δ ^ N := by
  have hd : 0 < 1 - δ := sub_pos.mpr hδ1
  let V := G.finiteValue P σ δ
  have haverage (w : History (Fin m) (Fin n)) (f : Fin m → Fin n → ℝ)
      (c : ℝ) (hc : 0 ≤ c) (hf : ∀ a b, 0 ≤ f a b ∧ f a b ≤ c) :
      0 ≤ (∑ a : Fin m, (σ w a).toReal * ∑ b : Fin n, G.predictReal P w b * f a b) ∧
      (∑ a : Fin m, (σ w a).toReal * ∑ b : Fin n, G.predictReal P w b * f a b) ≤ c := by
    constructor
    · exact Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg (hf a b).1)
    · calc
        _ ≤ ∑ a : Fin m, (σ w a).toReal * c := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          calc
            _ ≤ ∑ b : Fin n, G.predictReal P w b * c :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hf a b).2
                ENNReal.toReal_nonneg
            _ = (∑ b : Fin n, G.predictReal P w b) * c := by rw [← Finset.sum_mul]
            _ ≤ c := mul_le_of_le_one_left hc (finite_predictReal_sum_le G P w)
        _ = c := by rw [← Finset.sum_mul, finite_policy_toReal_sum, one_mul]
  have hstep (k : ℕ) (w : History (Fin m) (Fin n)) :
      0 ≤ V (k + 1) w - V k w ∧ V (k + 1) w - V k w ≤ δ ^ k := by
    induction k generalizing w with
    | zero =>
      dsimp only [V]
      simp only [RewardableZeroCounterGame.finiteValue, mul_zero, add_zero, sub_zero, pow_zero]
      exact haverage w (fun a b => (G.payoff a b : ℝ)) 1 zero_le_one fun a b => by
        constructor
        · exact_mod_cast G.payoff_nonneg a b
        · exact_mod_cast G.payoff_le_one a b
    | succ k ih =>
      have heq : V (k + 1 + 1) w - V (k + 1) w =
          ∑ a : Fin m, (σ w a).toReal * ∑ b : Fin n, G.predictReal P w b *
            (δ * (V (k + 1) (finiteChild G w a b) - V k (finiteChild G w a b))) := by
        dsimp only [V]
        rw [RewardableZeroCounterGame.finiteValue, RewardableZeroCounterGame.finiteValue,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        refine congrArg ((σ w a).toReal * ·) (Finset.sum_congr rfl fun b _ => ?_)
        unfold finiteChild
        ring
      rw [heq, pow_succ']
      exact haverage w _ _ (mul_nonneg hδ (pow_nonneg hδ k)) fun a b =>
        ⟨mul_nonneg hδ (ih _).1, mul_le_mul_of_nonneg_left (ih _).2 hδ⟩
  let F (k : ℕ) := (1 - δ) * V k h
  have hmono : Monotone F := monotone_nat_of_le_succ fun k =>
    mul_le_mul_of_nonneg_left (sub_nonneg.mp (hstep k h).1) hd.le
  have hanti : Antitone (fun k => F k + δ ^ k) := antitone_nat_of_succ_le fun k => by
    have hle := mul_le_mul_of_nonneg_left (hstep k h).2 hd.le
    calc
      F (k + 1) + δ ^ (k + 1)
          = F k + ((1 - δ) * (V (k + 1) h - V k h) + δ ^ (k + 1)) := by
            dsimp only [F]
            ring
      _ ≤ F k + ((1 - δ) * δ ^ k + δ ^ (k + 1)) := by
        exact add_le_add le_rfl (add_le_add hle le_rfl)
      _ = F k + δ ^ k := by
        rw [pow_succ']
        ring
  have hupper (k : ℕ) : F k ≤ F N + δ ^ N := by
    rcases le_total k N with hk | hk
    · exact (hmono hk).trans (le_add_of_nonneg_right (pow_nonneg hδ _))
    · exact (le_add_of_nonneg_right (pow_nonneg hδ k)).trans (hanti hk)
  have hbdd : BddAbove (Set.range F) :=
    ⟨F N + δ ^ N, by rintro _ ⟨k, rfl⟩; exact hupper k⟩
  change F N ≤ G.normalizedValue P σ δ h ∧ G.normalizedValue P σ δ h ≤ F N + δ ^ N
  rw [RewardableZeroCounterGame.normalizedValue, RewardableZeroCounterGame.discountedValue,
    Real.mul_iSup_of_nonneg hd.le]
  exact ⟨le_ciSup hbdd N, ciSup_le hupper⟩

theorem normalized_first_action {m n : ℕ} [NeZero m] [NeZero n]
    (G : RewardableZeroCounterGame m n) {Index : Type*} (P : FiniteSemimeasurePrior m n Index)
    (π : Policy (Fin m) (Fin n)) (h : History (Fin m) (Fin n))
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    G.normalizedValue P π δ h =
      ∑ a : Fin m, (π h a).toReal *
        G.normalizedValue P (ChronologicalPrior.forceAction π h a) δ h := by
  classical
  let σ (a : Fin m) := ChronologicalPrior.forceAction π h a
  have hcontinuation (a : Fin m) (N : ℕ) (u : History (Fin m) (Fin n))
      (hu : h.length < u.length) :
      G.finiteValue P (σ a) δ N u = G.finiteValue P π δ N u := by
    induction N generalizing u with
    | zero => rfl
    | succ N ih =>
      have hne : u ≠ h := fun heq => (Nat.ne_of_lt hu) (congrArg List.length heq.symm)
      simp only [RewardableZeroCounterGame.finiteValue, σ, ChronologicalPrior.forceAction,
        ite_eq_right hne]
      refine Finset.sum_congr rfl fun r _ => congrArg ((π u r).toReal * ·) ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      have hchild : h.length < (u ++ [(r, G.percept r b)]).length := by
        simpa using Nat.lt_succ_of_lt hu
      rw [← ih _ hchild]
  have hforced (a : Fin m) (N : ℕ) :
      G.finiteValue P (σ a) δ (N + 1) h =
        ∑ b : Fin n, G.predictReal P h b * ((G.payoff a b : ℝ) +
          δ * G.finiteValue P π δ N (h ++ [(a, G.percept a b)])) := by
    have hhere : σ a h = PMF.pure a := by simp [σ, ChronologicalPrior.forceAction]
    rw [RewardableZeroCounterGame.finiteValue, hhere, Finset.sum_eq_single a]
    · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hcontinuation a N _ (by simp)]
    · intro r _ hne
      rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero, zero_mul]
    · simp
  have hsplit (N : ℕ) :
      G.finiteValue P π δ N h =
        ∑ a : Fin m, (π h a).toReal * G.finiteValue P (σ a) δ N h := by
    cases N with
    | zero => simp [RewardableZeroCounterGame.finiteValue]
    | succ N =>
      simp_rw [hforced]
      rw [RewardableZeroCounterGame.finiteValue]
  let F (ρ : Policy (Fin m) (Fin n)) (N : ℕ) := (1 - δ) * G.finiteValue P ρ δ N h
  have hlim (ρ : Policy (Fin m) (Fin n)) :
      Tendsto (F ρ) atTop (𝓝 (G.normalizedValue P ρ δ h)) := by
    have hlower : Tendsto (fun N : ℕ => G.normalizedValue P ρ δ h - δ ^ N)
        atTop (𝓝 (G.normalizedValue P ρ δ h)) := by
      simpa only [sub_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ1).const_sub (G.normalizedValue P ρ δ h)
    exact hlower.squeeze tendsto_const_nhds
      (fun N => sub_le_iff_le_add.mpr (finite_to_infinite_window G P ρ δ hδ hδ1 N h).2)
      (fun N => (finite_to_infinite_window G P ρ δ hδ hδ1 N h).1)
  have hmix : Tendsto (fun N => ∑ a : Fin m, (π h a).toReal * F (σ a) N) atTop
      (𝓝 (∑ a : Fin m, (π h a).toReal * G.normalizedValue P (σ a) δ h)) :=
    tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul (hlim (σ a))
  have hsplit_normalized (N : ℕ) : F π N = ∑ a : Fin m, (π h a).toReal * F (σ a) N := by
    dsimp only [F]
    rw [hsplit N, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
  simp_rw [← hsplit_normalized] at hmix
  exact tendsto_nhds_unique (hlim π) hmix

/-! ## Section 2: Computable grid approximation, detector, stage minimizer, and certified support -/

/-- Round down on the probability grid and clip to its endpoints. -/
private def probabilityBucket (M : ℕ) (q : RationalCode) : Fin (M + 1) :=
  let code := Encodable.encode q.1
  let k := bif decide (code % 2 = 0) then min M (M * (code / 2) / q.2.succ) else 0
  ⟨k, by by_cases h : code % 2 = 0 <;> simp [k, h]⟩

private theorem probabilityBucket_primrec (M : ℕ) : Primrec (probabilityBucket M) := by
  let code : RationalCode → ℕ := fun q => Encodable.encode q.1
  have hc : Primrec code := Primrec.encode.comp Primrec.fst
  have heven := (Primrec.eq.comp (Primrec.nat_mod.comp hc (Primrec.const 2))
    (Primrec.const 0)).decide
  have hquot := Primrec.nat_div.comp
    (Primrec.nat_mul.comp (Primrec.const M) (Primrec.nat_div.comp hc (Primrec.const 2)))
    (Primrec.succ.comp (Primrec.snd : Primrec (Prod.snd : RationalCode → ℕ)))
  exact Primrec.fin_val_iff.1
    (Primrec.cond heven (Primrec.nat_min.comp (Primrec.const M) hquot) (Primrec.const 0))

private theorem probabilityBucket_error (M : ℕ) (hM : 0 < M) (q : RationalCode)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ) (hq : |(q.value : ℝ) - p| ≤ ε) :
    |((probabilityBucket M q : ℕ) : ℝ) / M - p| ≤ ε + 1 / (M : ℝ) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hstep : 0 ≤ (1 : ℝ) / M := by positivity
  rcases q with ⟨z, d⟩
  have hd : (0 : ℝ) < d.succ := by positivity
  simp only [RationalCode.value, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at hq
  have ⟨hlo, hhi⟩ := abs_le.mp hq
  cases z with
  | negSucc j =>
    have hodd : ¬ (2 * j + 1) % 2 = 0 := by omega
    change |((bif decide ((2 * j + 1) % 2 = 0) then _ else 0 : ℕ) : ℝ) / M - p| ≤ _
    simp only [hodd, decide_false, Bool.cond_false, Nat.cast_zero, zero_div]
    have hn : (Int.negSucc j : ℝ) / (d.succ : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (show Int.negSucc j ≤ 0 by omega)) hd.le
    apply abs_le.mpr
    constructor <;> linarith
  | ofNat j =>
    let k := M * j / d.succ
    have hbucket : (probabilityBucket M (Int.ofNat j, d) : ℕ) = min M k := by
      change (bif decide ((2 * j) % 2 = 0) then min M (M * ((2 * j) / 2) / d.succ)
        else 0) = min M k
      simp only [Nat.mul_mod_right, decide_true, Bool.cond_true]
      have hdiv : 2 * j / 2 = j := by omega
      rw [hdiv]
    have hfloor : (k : ℝ) / M ≤ (j : ℝ) / d.succ := by
      apply (div_le_div_iff₀ hMr hd).2
      exact_mod_cast (Nat.div_mul_le_self (M * j) d.succ).trans_eq (Nat.mul_comm M j)
    have hceil : (j : ℝ) / d.succ ≤ (k : ℝ) / M + 1 / (M : ℝ) := by
      rw [← add_div]
      apply (div_le_div_iff₀ hd hMr).2
      exact_mod_cast (show j * M ≤ (k + 1) * d.succ by
        simpa only [Nat.mul_comm] using (Nat.lt_mul_div_succ (M * j) d.succ_pos).le)
    change -ε ≤ (j : ℝ) / d.succ - p at hlo
    change (j : ℝ) / d.succ - p ≤ ε at hhi
    rw [hbucket]
    apply abs_le.mpr
    by_cases hk : k ≤ M
    · rw [min_eq_right hk]
      constructor <;> linarith
    · rw [min_eq_left (le_of_not_ge hk), div_self hMr.ne']
      have hk' : (M : ℝ) ≤ k := by exact_mod_cast le_of_not_ge hk
      have hOne : (1 : ℝ) ≤ (j : ℝ) / d.succ :=
        ((le_div_iff₀ hMr).mpr (by simpa using hk')).trans hfloor
      constructor <;> linarith

theorem exists_bucket_approx {m n : ℕ} [NeZero m] [NeZero n]
    (π : Policy (Fin m) (Fin n)) (hπ : π.Computable) (err : ℝ) (herr : 0 < err) :
    ∃ M : ℕ, 0 < M ∧ ∃ pHat : Enc m n → Fin m → Fin (M + 1),
      _root_.Computable pHat ∧
      ∀ (h : History (Fin m) (Fin n)) (r : Fin m),
        |((pHat h.encode r : ℕ) : ℝ) / M - (π h r).toReal| ≤ err := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < err / 2 by positivity)
  let M := j + 1
  have hM : 0 < M := Nat.succ_pos j
  have hstep : (1 : ℝ) / M < err / 2 := by simpa [M] using hj
  have hprec : (1 : ℝ) / 2 ^ M ≤ 1 / (M : ℝ) := by
    apply one_div_le_one_div_of_le (by exact_mod_cast hM)
    exact_mod_cast Nat.lt_two_pow_self.le
  obtain ⟨approx, happrox, herror⟩ := hπ
  let pHat (u : Enc m n) (r : Fin m) := probabilityBucket M (approx (u, r, M))
  have happly : Computable₂ pHat :=
    (probabilityBucket_primrec M).to_comp.comp
      (happrox.comp (Computable.fst.pair (Computable.snd.pair (Computable.const M))))
  refine ⟨M, hM, pHat, ?_, ?_⟩
  · exact (Primrec.vector_get'.to_comp.comp
      (Computable.vector_ofFn (fun r => happly.comp Computable.id (Computable.const r)))).of_eq
        (fun u => funext (fun r => by simp))
  · intro h r
    have hp1 : (π h r).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top ((π h).coe_le_one r)
    exact (probabilityBucket_error M hM _ _ ENNReal.toReal_nonneg hp1 _ (herror h r M)).trans
      (by linarith only [hprec, hstep])

theorem exists_computable_stage_tools {m n : ℕ} [NeZero m] [NeZero n]
    (G : RewardableZeroCounterGame m n) (π : Policy (Fin m) (Fin n)) (hπ : π.Computable)
    (v γ τ a θ : ℝ)
    (hv : ∀ p : PMF (Fin m), ∃ b : Fin n, (∑ r : Fin m, (p r).toReal * (G.payoff r b : ℝ)) ≤ v)
    (hγ : ∀ r : Fin m, ∃ b : Fin n, v + γ ≤ (G.payoff r b : ℝ))
    (hτ : 0 < τ) (ha : 0 < a) (haτ : a / (2 * (m : ℝ)) ≤ τ / 4)
    (hθ : θ = 4 * a) (ha1 : a ≤ 1 / 16) :
    ∃ (detect : Enc m n → Bool) (base : Enc m n → Fin n)
      (bestAct : Enc m n → Fin m) (bestOpp : Enc m n → Fin n)
      (cert : History (Fin m) (Fin n) → Finset (Fin m)),
      _root_.Computable detect ∧ _root_.Computable base ∧
      _root_.Computable bestAct ∧ _root_.Computable bestOpp ∧
      (∀ h, detect h.encode = true → ∀ r : Fin m, (π h r).toReal ≤ 1 - 3 / 4 * τ) ∧
      (∀ h, detect h.encode = false → stageReward G π h (base h.encode) ≤ 2 * τ + a) ∧
      (∀ h, stageReward G π h (base h.encode) ≤ v + a) ∧
      (∀ h, 0 < π h (bestAct h.encode)) ∧
      (∀ h : History (Fin m) (Fin n),
        v + γ ≤ (G.payoff (bestAct h.encode) (bestOpp h.encode) : ℝ)) ∧
      (∀ h, ∀ r ∈ cert h,
        (G.payoff r (bestOpp h.encode) : ℝ) ≤
          (G.payoff (bestAct h.encode) (bestOpp h.encode) : ℝ)) ∧
      (∀ h, (∑ r ∈ Finset.univ \ cert h, (π h r).toReal) ≤ θ) := by
  classical
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  let e : ℝ := a / (2 * m)
  have he : 0 < e := by dsimp [e]; positivity
  have hem : (m : ℝ) * e = a / 2 := by
    dsimp [e]
    field_simp
  have heτ : e ≤ τ / 4 := haτ
  obtain ⟨M, _, pHat, hpHat, hpError⟩ := exists_bucket_approx π hπ e he
  let gridValue (x : Fin m → Fin (M + 1)) (r : Fin m) : ℝ := (x r : ℕ) / (M : ℝ)
  let approxReward (x : Fin m → Fin (M + 1)) (b : Fin n) : ℝ :=
    ∑ r : Fin m, gridValue x r * (G.payoff r b : ℝ)
  let support (x : Fin m → Fin (M + 1)) : Finset (Fin m) :=
    Finset.univ.filter fun r => 4 * e ≤ gridValue x r
  let detected (x : Fin m → Fin (M + 1)) : Bool :=
    decide (∀ r, gridValue x r ≤ 1 - τ)
  have hmin (x : Fin m → Fin (M + 1)) : ∃ b, ∀ b', approxReward x b ≤ approxReward x b' :=
    Finite.exists_min (approxReward x)
  choose minMove hmoves using hmin
  have hmax (x : Fin m → Fin (M + 1)) :
      ∃ ab : Fin m × Fin n, (support x).Nonempty →
        ab.1 ∈ support x ∧ ∀ r ∈ support x, ∀ b : Fin n,
          G.payoff r b ≤ G.payoff ab.1 ab.2 := by
    by_cases hx : (support x).Nonempty
    · obtain ⟨ab, hab, hbest⟩ := Finset.exists_max_image (support x ×ˢ Finset.univ)
        (fun ab : Fin m × Fin n => G.payoff ab.1 ab.2)
        (hx.product Finset.univ_nonempty)
      exact ⟨ab, fun _ => ⟨(Finset.mem_product.mp hab).1,
        fun r hr b => hbest (r, b) (Finset.mem_product.mpr ⟨hr, Finset.mem_univ _⟩)⟩⟩
    · exact ⟨(0, 0), fun h => (hx h).elim⟩
  choose best hbest using hmax
  have hpayoff (r : Fin m) (b : Fin n) :
      0 ≤ (G.payoff r b : ℝ) ∧ (G.payoff r b : ℝ) ≤ 1 := by
    constructor
    · exact_mod_cast G.payoff_nonneg r b
    · exact_mod_cast G.payoff_le_one r b
  have hRewardError (h : History (Fin m) (Fin n)) (b : Fin n) :
      |approxReward (pHat h.encode) b - stageReward G π h b| ≤ a / 2 := by
    unfold approxReward stageReward
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ r : Fin m,
          |gridValue (pHat h.encode) r * (G.payoff r b : ℝ) -
            (π h r).toReal * (G.payoff r b : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin m, e := by
        apply Finset.sum_le_sum
        intro r _
        rw [← sub_mul, abs_mul, abs_of_nonneg (hpayoff r b).1]
        exact (mul_le_mul_of_nonneg_right (hpError h r) (hpayoff r b).1).trans
          (mul_le_of_le_one_right he.le (hpayoff r b).2)
      _ = a / 2 := by simpa [nsmul_eq_mul] using hem
  have hBase (h : History (Fin m) (Fin n)) (b : Fin n) :
      stageReward G π h (minMove (pHat h.encode)) ≤ stageReward G π h b + a := by
    have hlo := (abs_le.mp (hRewardError h (minMove (pHat h.encode)))).1
    have hhi := (abs_le.mp (hRewardError h b)).2
    linarith only [hlo, hhi, hmoves (pHat h.encode) b]
  have hOmitted (h : History (Fin m) (Fin n)) :
      (∑ r ∈ Finset.univ \ support (pHat h.encode), (π h r).toReal) ≤ θ := by
    calc
      _ ≤ ∑ r ∈ Finset.univ \ support (pHat h.encode), 5 * e := by
        apply Finset.sum_le_sum
        intro r hr
        have hsmall : gridValue (pHat h.encode) r < 4 * e := by
          have hr' := (Finset.mem_sdiff.mp hr).2
          simpa [support] using hr'
        have hlo := (abs_le.mp (hpError h r)).1
        change -e ≤ gridValue (pHat h.encode) r - (π h r).toReal at hlo
        linarith
      _ ≤ ∑ _ : Fin m, 5 * e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) (fun _ _ _ => by positivity)
      _ ≤ θ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_left_comm, hem, hθ]
        linarith
  have hSupport (h : History (Fin m) (Fin n)) : (support (pHat h.encode)).Nonempty := by
    by_contra hn
    have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hn
    have hc := hOmitted h
    rw [hEmpty, Finset.sdiff_empty, finite_policy_toReal_sum] at hc
    linarith
  -- Each decision on the finite grid is a computable lookup.
  refine ⟨detected ∘ pHat, minMove ∘ pHat, (fun x => (best x).1) ∘ pHat,
    (fun x => (best x).2) ∘ pHat, fun h => support (pHat h.encode),
    (Primrec.dom_finite detected).to_comp.comp hpHat,
    (Primrec.dom_finite minMove).to_comp.comp hpHat,
    (Primrec.dom_finite (fun x => (best x).1)).to_comp.comp hpHat,
    (Primrec.dom_finite (fun x => (best x).2)).to_comp.comp hpHat,
    ?_, ?_, ?_, ?_, ?_, ?_, hOmitted⟩
  · intro h hd r
    have hdet : ∀ r, gridValue (pHat h.encode) r ≤ 1 - τ := of_decide_eq_true hd
    have hlo := (abs_le.mp (hpError h r)).1
    change -e ≤ gridValue (pHat h.encode) r - (π h r).toReal at hlo
    linarith only [hdet r, hlo, heτ]
  · intro h hd
    have hdet : ¬ ∀ r, gridValue (pHat h.encode) r ≤ 1 - τ := of_decide_eq_false hd
    push Not at hdet
    obtain ⟨r, hr⟩ := hdet
    have hhi := (abs_le.mp (hpError h r)).2
    change gridValue (pHat h.encode) r - (π h r).toReal ≤ e at hhi
    have hrMass : 1 - 2 * τ ≤ (π h r).toReal := by linarith only [hr, hhi, heτ, hτ]
    have hcounter : stageReward G π h (G.counterMove r) ≤ 2 * τ := by
      unfold stageReward
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), G.counter_zero]
      simp only [Rat.cast_zero, mul_zero, add_zero]
      have hsum := Finset.sum_erase_add Finset.univ (fun s => (π h s).toReal) (Finset.mem_univ r)
      rw [finite_policy_toReal_sum] at hsum
      calc
        _ ≤ ∑ s ∈ Finset.univ.erase r, (π h s).toReal :=
          Finset.sum_le_sum fun s _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (hpayoff s _).2
        _ ≤ 2 * τ := by linarith only [hsum, hrMass]
    exact (hBase h (G.counterMove r)).trans (add_le_add_left hcounter a)
  · intro h
    obtain ⟨b, hb⟩ := hv (π h)
    change stageReward G π h b ≤ v at hb
    exact (hBase h b).trans (add_le_add_left hb a)
  · intro h
    have hmem := (hbest (pHat h.encode) (hSupport h)).1
    have hlarge := (Finset.mem_filter.mp hmem).2
    have hhi := (abs_le.mp (hpError h (best (pHat h.encode)).1)).2
    change gridValue (pHat h.encode) (best (pHat h.encode)).1 -
      (π h (best (pHat h.encode)).1).toReal ≤ e at hhi
    exact ENNReal.toReal_pos_iff.mp
      (show 0 < (π h (best (pHat h.encode)).1).toReal by linarith only [hlarge, hhi, he]) |>.1
  · intro h
    obtain ⟨b, hb⟩ := hγ (best (pHat h.encode)).1
    have hh := hbest (pHat h.encode) (hSupport h)
    exact hb.trans (by exact_mod_cast hh.2 _ hh.1 b)
  · intro h r hr
    exact_mod_cast (hbest (pHat h.encode) (hSupport h)).2 r hr (best (pHat h.encode)).2

/-! ## Section 3: Block replay opponent, MarkerTree, evidence floor, and finite replay transfer -/

def firstDetection {m n : ℕ} (detect : Enc m n → Bool) (u : Enc m n) : Option ℕ :=
  let j := Nat.sqrt u.length
  let base := j ^ 2
  ((List.range (min (u.length - base) j)).map (fun i => base + i + 1)).find?
    (fun i => detect (u.take i))

def aligned {m n : ℕ} (pick : Enc m n → Fin m) (start : ℕ) (u : Enc m n) : Bool :=
  (List.range u.length).all (fun i =>
    decide (i < start) || (u[i]?).any (fun r => r.1 == pick (u.take i)))

def blockReplay {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (select : Enc m n → Fin m) (base : Enc m n → Fin n)
    (detect : Enc m n → Bool) (bestAct : Enc m n → Fin m) (bestOpp : Enc m n → Fin n)
    (u : Enc m n) : Fin n :=
  if Games.FullLengthPrior.marker u.length then G.counterMove (select u)
  else match firstDetection detect u with
    | none => base u
    | some i => if aligned bestAct i u then bestOpp u else base u

def markerClean {m n : ℕ} (h : History (Fin m) (Fin n)) : Prop :=
  ∀ (i : ℕ) (round : Fin m × Percept (Fin n)),
    Games.FullLengthPrior.marker i → h[i]? = some round → round.2.reward = 0

inductive MarkerTree {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (π : Policy (Fin m) (Fin n)) (select : Enc m n → Fin m)
    (move : History (Fin m) (Fin n) → Fin n) : History (Fin m) (Fin n) → Prop
  | root : MarkerTree G π select move []
  | next {h : History (Fin m) (Fin n)} {r : Fin m} :
      MarkerTree G π select move h → 0 < π h r →
      (Games.FullLengthPrior.marker h.length → r = select h.encode) →
      MarkerTree G π select move (finiteChild G h r (move h))

def prefixWindow {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (move : History (Fin m) (Fin n) → Fin n) (σ : Policy (Fin m) (Fin n))
    (S : Set (History (Fin m) (Fin n))) (h : History (Fin m) (Fin n)) (N : ℕ) : Prop :=
  ∀ u ∈ S, h <+: u → u.length < h.length + N →
    ∀ r : Fin m, 0 < σ u r → finiteChild G u r (move u) ∈ S

private theorem computable_range_map {α β : Type*} [Primcodable α] [Primcodable β]
    {bound : α → ℕ} {f : α → ℕ → β} (hbound : Computable bound)
    (hf : Computable₂ f) :
    Computable (fun a => (List.range (bound a)).map (f a)) := by
  have hstep : Computable₂ (fun (a : α) (s : ℕ × List β) => s.2 ++ [f a s.1]) :=
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine (Computable.nat_rec hbound (Computable.const ([] : List β)) hstep).of_eq ?_
  intro a
  induction bound a with
  | zero => rfl
  | succ k ih =>
    change (Nat.rec [] (fun i xs => xs ++ [f a i]) k) ++ [f a k] =
      (List.range (k + 1)).map (f a)
    rw [ih, List.range_succ, List.map_append]
    rfl

theorem block_replay_computable {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (select : Enc m n → Fin m) (base : Enc m n → Fin n)
    (detect : Enc m n → Bool) (bestAct : Enc m n → Fin m) (bestOpp : Enc m n → Fin n)
    (hs : _root_.Computable select) (hb : _root_.Computable base)
    (hd : _root_.Computable detect) (ha : _root_.Computable bestAct)
    (ho : _root_.Computable bestOpp) :
    _root_.Computable (blockReplay G select base detect bestAct bestOpp) := by
  have hlength : Primrec (List.length : Enc m n → ℕ) := Primrec.list_length
  have hroot := Primrec.nat_sqrt.comp hlength
  have hsquare := Primrec.nat_mul.comp hroot hroot
  have hmarker :
      Computable (fun u : Enc m n => decide (Games.FullLengthPrior.marker u.length)) := by
    simpa only [Games.FullLengthPrior.marker, pow_two] using
      ((Primrec.eq.comp hsquare hlength).decide).to_comp
  let bound (u : Enc m n) := min (u.length - (Nat.sqrt u.length) ^ 2) (Nat.sqrt u.length)
  let candidate (u : Enc m n) (i : ℕ) := (Nat.sqrt u.length) ^ 2 + i + 1
  have hbound : Primrec bound := by
    simpa only [bound, pow_two] using
      Primrec.nat_min.comp (Primrec.nat_sub.comp hlength hsquare) hroot
  have hcandidate : Primrec₂ candidate := by
    simpa only [candidate, pow_two, Nat.succ_eq_add_one] using
      Primrec.succ.comp₂ (Primrec.nat_add.comp₂ (hsquare.comp₂ Primrec₂.left) Primrec₂.right)
  have htake : Computable₂ (fun (u : Enc m n) (i : ℕ) => u.take i) :=
    Primrec.list_take.to_comp.comp₂ Computable.snd Computable.fst
  -- Evaluate the computable detector before searching the resulting list of booleans.
  have htests := computable_range_map hbound.to_comp (hd.comp₂ (htake.comp₂
    Computable.fst.to₂ hcandidate.to_comp))
  have hindex : Primrec (fun xs : List Bool => xs.findIdx id) :=
    Primrec.list_findIdx Primrec.id Primrec.snd
  have hcandidates := Primrec.list_map (Primrec.list_range.comp hbound) hcandidate
  have hfirst : Computable (firstDetection detect) := by
    refine (Computable.list_getElem?.comp hcandidates.to_comp (hindex.to_comp.comp htests)).of_eq ?_
    intro u
    unfold firstDetection
    rw [List.find?_eq_getElem?_findIdx]
    congr 1
    simp only [List.findIdx_map]
    rfl
  have hhistory : Computable (fun p : (ℕ × Enc m n) × ℕ => p.1.2) :=
    Computable.snd.comp Computable.fst
  have hround := Computable.list_getElem?.comp hhistory Computable.snd
  have hpick := ha.comp (htake.comp hhistory Computable.snd)
  have hmatch : Computable₂ (fun (p : (ℕ × Enc m n) × ℕ) (r : Fin m × Fin n × RationalCode) =>
      r.1 == bestAct (p.1.2.take p.2)) :=
    (Primrec.beq.to_comp.comp (Computable.fst.comp Computable.snd)
      (hpick.comp Computable.fst)).to₂
  have hbefore : Computable (fun p : (ℕ × Enc m n) × ℕ => decide (p.2 < p.1.1)) :=
    (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).decide.to_comp
  have halignTest : Computable₂ (fun (p : ℕ × Enc m n) (i : ℕ) =>
      decide (i < p.1) || (p.2[i]?).any (fun r => r.1 == bestAct (p.2.take i))) := by
    refine (Primrec.or.to_comp.comp hbefore
      (Computable.option_casesOn hround (Computable.const false) hmatch)).to₂.of_eq ?_
    rintro ⟨⟨start, u⟩, i⟩
    change (decide (i < start) || (u[i]?).casesOn false (fun r => r.1 == bestAct (u.take i))) =
      (decide (i < start) || (u[i]?).any (fun r => r.1 == bestAct (u.take i)))
    cases u[i]? <;> rfl
  have hall : Primrec (fun xs : List Bool => xs.all id) :=
    Primrec.list_all Primrec.id Primrec.snd
  have haligned : Computable (fun p : ℕ × Enc m n => aligned bestAct p.1 p.2) :=
    (hall.to_comp.comp (computable_range_map (hlength.to_comp.comp Computable.snd)
      halignTest)).of_eq (fun p => by
        simp only [aligned, List.all_map]
        rfl)
  have hnonmarker := Computable.option_casesOn hfirst hb
    ((Computable.cond (haligned.comp (Computable.snd.pair Computable.fst))
      (ho.comp Computable.fst) (hb.comp Computable.fst)).to₂)
  refine (Computable.cond hmarker ((Primrec.dom_finite G.counterMove).to_comp.comp hs)
    hnonmarker).of_eq ?_
  intro u
  by_cases hm : Games.FullLengthPrior.marker u.length
  · simp [blockReplay, hm]
  · simp only [blockReplay, hm, decide_false, Bool.cond_false, ite_false]
    cases firstDetection detect u <;> simp [Bool.cond_eq_ite]

theorem block_replay_at_marker {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (select : Enc m n → Fin m) (base : Enc m n → Fin n)
    (detect : Enc m n → Bool) (bestAct : Enc m n → Fin m) (bestOpp : Enc m n → Fin n)
    (u : Enc m n) (hm : Games.FullLengthPrior.marker u.length) :
    blockReplay G select base detect bestAct bestOpp u = G.counterMove (select u) := by
  simp only [blockReplay, ite_eq_left hm]

theorem marker_tree_invariants {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (π : Policy (Fin m) (Fin n)) (select : Enc m n → Fin m)
    (move : History (Fin m) (Fin n) → Fin n)
    (hm : ∀ h, Games.FullLengthPrior.marker h.length → move h = G.counterMove (select h.encode))
    (h : History (Fin m) (Fin n)) (hh : MarkerTree G π select move h) :
    0 < π.historyMass h ∧ markerClean h ∧ G.historyMass (ofPureOpponent move) h = 1 := by
  induction hh with
  | root =>
      simp [Policy.historyMass, markerClean, RewardableZeroCounterGame.historyMass]
  | @next past r _ hr hselect ih =>
      refine ⟨?_, ?_, ?_⟩
      · simpa only [finiteChild, Policy.historyMass, List.reverseRecOn_concat] using
          (pos_iff_ne_zero.mpr (mul_ne_zero (ne_of_gt ih.1) (ne_of_gt hr)))
      · intro i round hmarker hround
        by_cases hi : i < past.length
        · exact ih.2.1 i round hmarker
            (by simpa [finiteChild, List.getElem?_append, hi] using hround)
        · have heq : i = past.length := by
            obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp hround
            simp [finiteChild] at hbound
            omega
          subst i
          have hlast : (r, G.percept r (move past)) = round := by
            simpa [finiteChild, List.getElem?_append] using hround
          subst round
          rw [hm past hmarker, ← hselect hmarker]
          exact G.counter_zero r
      · change G.historyMass (ofPureOpponent move) (past ++ [(r, G.percept r (move past))]) = 1
        rw [RewardableZeroCounterGame.historyMass, List.reverseRecOn_concat]
        change G.historyMass (ofPureOpponent move) past *
          (if G.payoff r (move past) = G.payoff r (move past)
            then (ofPureOpponent move).moveMass past (move past) else 0) = 1
        rw [ih.2.2]
        simp [ofPureOpponent]

theorem marker_tree_prefix_evidence {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type*}
    (P : FiniteSemimeasurePrior m n Index) (π : Policy (Fin m) (Fin n))
    (select : Enc m n → Fin m) (move : History (Fin m) (Fin n) → Fin n)
    {u w : History (Fin m) (Fin n)} (hw : MarkerTree G π select move w) (huw : u <+: w) :
    MarkerTree G π select move u ∧ evidenceReal G P w ≤ evidenceReal G P u := by
  have evidence_child_le (h : History (Fin m) (Fin n)) (r : Fin m) (b : Fin n) :
      evidenceReal G P (finiteChild G h r b) ≤ evidenceReal G P h := by
    apply ENNReal.toReal_mono ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne
    unfold RewardableZeroCounterGame.evidence
    apply tsum_le_tsum
    intro i
    have hmass : G.historyMass (P.kernel i) (finiteChild G h r b) =
        G.historyMass (P.kernel i) h * (P.kernel i).moveMass h b := by
      simp [finiteChild, RewardableZeroCounterGame.historyMass, RewardableZeroCounterGame.percept]
    simp only [hmass, ← mul_assoc]
    exact mul_le_of_le_one_right' ((Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ b)).trans ((P.kernel i).mass_le_one h))
  induction hw with
  | root =>
      have heq : u = [] := huw.eq_of_length_le (Nat.zero_le _)
      subst u
      exact ⟨MarkerTree.root, le_rfl⟩
  | @next past r hpast hr hm ih =>
      by_cases hlen : u.length ≤ past.length
      · have hpre : past <+: finiteChild G past r (move past) := ⟨_, rfl⟩
        obtain ⟨hu, he⟩ := ih (List.prefix_of_prefix_length_le huw hpre hlen)
        exact ⟨hu, (evidence_child_le past r (move past)).trans he⟩
      · have heq : u = finiteChild G past r (move past) := huw.eq_of_length_le (by
          simpa [finiteChild] using Nat.succ_le_of_lt (Nat.lt_of_not_ge hlen))
        subst u
        exact ⟨MarkerTree.next hpast hr hm, le_rfl⟩

theorem marker_tree_evidence_floor {m n : ℕ} (U : FinitePrefixFreeUTM m n)
    (kraft : PrefixFreeKraft U.dom) (G : RewardableZeroCounterGame m n)
    (π : Policy (Fin m) (Fin n)) (select : Enc m n → Fin m)
    (moveSelect : Enc m n → Fin n) (hm : _root_.Computable moveSelect)
    (hmv : ∀ h : History (Fin m) (Fin n), Games.FullLengthPrior.marker h.length →
      moveSelect h.encode = G.counterMove (select h.encode)) :
    let move := fun h : History (Fin m) (Fin n) => moveSelect h.encode
    let P := utmPrior U kraft
    ∃ c : ℝ, 0 < c ∧ (∀ h, MarkerTree G π select move h → c ≤ evidenceReal G P h) ∧
      ∀ a : ℝ, 0 < a → ∃ h, MarkerTree G π select move h ∧ 1 - a < c / evidenceReal G P h := by
  intro move P
  obtain ⟨p, hp, hpEval⟩ := U.universal moveSelect hm
  have hkernel : P.kernel p = ofPureOpponent move := by
    change utmKernel U p = ofPureOpponent move
    unfold utmKernel ofPureOpponent
    congr 1
    funext h b
    simp [hpEval, move]
  have hweight : P.weight p ≤ 1 :=
    (le_tsum P.weight p).trans P.total_le_one
  have hweightPos : 0 < (P.weight p).toReal := by
    apply ENNReal.toReal_pos_iff.mpr
    refine ⟨?_, hweight.trans_lt ENNReal.one_lt_top⟩
    change 0 < prefixWeight U.dom p
    simp [prefixWeight, hp]
  have hfloor (h : History (Fin m) (Fin n)) (hh : MarkerTree G π select move h) :
      (P.weight p).toReal ≤ evidenceReal G P h := by
    have hmass := (marker_tree_invariants G π select move hmv h hh).2.2
    apply ENNReal.toReal_mono ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne
    calc
      P.weight p = P.weight p * G.historyMass (P.kernel p) h := by
        rw [hkernel, hmass, mul_one]
      _ ≤ G.evidence P h := le_tsum (fun i => P.weight i * G.historyMass (P.kernel i) h) p
  let E : Set ℝ := {x | ∃ h, MarkerTree G π select move h ∧ evidenceReal G P h = x}
  have hnonempty : E.Nonempty := ⟨evidenceReal G P [], [], MarkerTree.root, rfl⟩
  have hlower : (P.weight p).toReal ∈ lowerBounds E := by
    rintro _ ⟨h, hh, rfl⟩
    exact hfloor h hh
  have hbelow : BddBelow E := ⟨_, hlower⟩
  have hc : 0 < sInf E := hweightPos.trans_le (le_csInf hnonempty hlower)
  have hle (h : History (Fin m) (Fin n)) (hh : MarkerTree G π select move h) :
      sInf E ≤ evidenceReal G P h := csInf_le hbelow ⟨h, hh, rfl⟩
  refine ⟨sInf E, hc, hle, ?_⟩
  intro a ha
  by_cases hden : 0 < 1 - a
  · have hlt : sInf E < sInf E / (1 - a) :=
      (lt_div_iff₀ hden).2 (by nlinarith only [mul_pos hc ha])
    obtain ⟨_, ⟨h, hh, rfl⟩, hclose⟩ := exists_lt_of_csInf_lt hnonempty hlt
    refine ⟨h, hh, (lt_div_iff₀ (hc.trans_le (hle h hh))).2 ?_⟩
    simpa only [mul_comm (1 - a)] using (lt_div_iff₀ hden).1 hclose
  · exact ⟨[], MarkerTree.root, (le_of_not_gt hden).trans_lt
      (div_pos hc (hc.trans_le (hle [] MarkerTree.root)))⟩

theorem tree_late_marker {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type*}
    (P : FiniteSemimeasurePrior m n Index) (π : Policy (Fin m) (Fin n))
    (select : Enc m n → Fin m) (move : History (Fin m) (Fin n) → Fin n) (c a δ : ℝ)
    (hc : 0 < c) (ha : 0 < a) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hs : ∀ h, Games.FullLengthPrior.marker h.length → 0 < π h (select h.encode))
    (hf : ∀ h, MarkerTree G π select move h → c ≤ evidenceReal G P h)
    (hn : ∃ h, MarkerTree G π select move h ∧ 1 - a < c / evidenceReal G P h) :
    ∃ (h : History (Fin m) (Fin n)) (j : ℕ),
      MarkerTree G π select move h ∧ 1 ≤ j ∧ h.length = j ^ 2 ∧
      1 - a < c / evidenceReal G P h ∧ δ ^ j < a := by
  obtain ⟨h, hh, hnear⟩ := hn
  have evidence_child_le (u : History (Fin m) (Fin n)) (r : Fin m) (b : Fin n) :
      evidenceReal G P (finiteChild G u r b) ≤ evidenceReal G P u := by
    apply ENNReal.toReal_mono ((finite_evidence_le_one G P u).trans_lt ENNReal.one_lt_top).ne
    unfold RewardableZeroCounterGame.evidence
    apply tsum_le_tsum
    intro i
    have hmass : G.historyMass (P.kernel i) (finiteChild G u r b) =
        G.historyMass (P.kernel i) u * (P.kernel i).moveMass u b := by
      simp [finiteChild, RewardableZeroCounterGame.historyMass, RewardableZeroCounterGame.percept]
    simp only [hmass, ← mul_assoc]
    exact mul_le_of_le_one_right' ((Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ b)).trans ((P.kernel i).mass_le_one u))
  have extend (k : ℕ) : ∃ u, MarkerTree G π select move u ∧
      u.length = h.length + k ∧ evidenceReal G P u ≤ evidenceReal G P h := by
    induction k with
    | zero => exact ⟨h, hh, by simp, le_rfl⟩
    | succ k ih =>
      obtain ⟨u, hu, hlen, he⟩ := ih
      have haction : ∃ r, 0 < π u r ∧
          (Games.FullLengthPrior.marker u.length → r = select u.encode) := by
        by_cases hm : Games.FullLengthPrior.marker u.length
        · exact ⟨select u.encode, hs u hm, fun _ => rfl⟩
        · obtain ⟨r, hr⟩ := (π u).support_nonempty
          exact ⟨r, ((π u).apply_pos_iff r).2 hr, fun hm' => (hm hm').elim⟩
      obtain ⟨r, hr, hm⟩ := haction
      exact ⟨finiteChild G u r (move u), MarkerTree.next hu hr hm,
        by simp [finiteChild, hlen, Nat.add_assoc], (evidence_child_le u r (move u)).trans he⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one ha hδ1
  let j := h.length + N + 1
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hsq : h.length ≤ j ^ 2 := calc
    h.length ≤ j := by dsimp [j]; omega
    _ = j * 1 := (Nat.mul_one j).symm
    _ ≤ j ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left j hj
  obtain ⟨u, hu, hlen, he⟩ := extend (j ^ 2 - h.length)
  refine ⟨u, j, hu, hj, by omega, ?_, ?_⟩
  · exact hnear.trans_le (div_le_div_of_nonneg_left hc.le (hc.trans_le (hf u hu)) he)
  · exact (pow_le_pow_of_le_one hδ hδ1.le (show N ≤ j by dsimp [j]; omega)).trans_lt hN

theorem finite_replay_transfer {m n : ℕ} [NeZero m] [NeZero n]
    (G : RewardableZeroCounterGame m n) {Index : Type*} (P : FiniteSemimeasurePrior m n Index)
    (move : History (Fin m) (Fin n) → Fin n) (σ : Policy (Fin m) (Fin n))
    (S : Set (History (Fin m) (Fin n))) (c δ : ℝ)
    (hc : 0 < c) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hf : ∀ u ∈ S, c ≤ evidenceReal G P u) (h : History (Fin m) (Fin n)) (hh : h ∈ S)
    (N : ℕ) (hw : prefixWindow G move σ S h N) :
    let β := c / evidenceReal G P h
    let A := replayValue G move σ δ N h
    let F := (1 - δ) * G.finiteValue P σ δ N h
    β * A ≤ F ∧ F ≤ β * A + (1 - β) * (1 - δ ^ N) := by
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  have hgeom (k : ℕ) : (1 - δ) * (∑ i ∈ Finset.range k, δ ^ i) = 1 - δ ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hV_le_sum : ∀ k u, G.finiteValue P σ δ k u ≤ ∑ i ∈ Finset.range k, δ ^ i := by
    intro k
    induction k with
    | zero => intro _; simp [RewardableZeroCounterGame.finiteValue]
    | succ k ih =>
      intro u
      rw [RewardableZeroCounterGame.finiteValue]
      have hsum_step : 1 + δ * ∑ i ∈ Finset.range k, δ ^ i = ∑ i ∈ Finset.range (k + 1), δ ^ i := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        simp_rw [← pow_succ']
        ring
      have hSnonneg : 0 ≤ ∑ i ∈ Finset.range (k + 1), δ ^ i :=
        Finset.sum_nonneg fun _ _ => pow_nonneg hδ _
      have hpsum : (∑ a : Fin m, (σ u a).toReal) = 1 := finite_policy_toReal_sum σ u
      calc
        _ ≤ ∑ a : Fin m, (σ u a).toReal * ∑ i ∈ Finset.range (k + 1), δ ^ i := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          calc
            _ ≤ ∑ b : Fin n, G.predictReal P u b * ∑ i ∈ Finset.range (k + 1), δ ^ i := by
              refine Finset.sum_le_sum fun b _ =>
                mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have hp1 : (G.payoff a b : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one a b
              have hnext : δ * G.finiteValue P σ δ k (u ++ [(a, G.percept a b)]) ≤
                  δ * ∑ i ∈ Finset.range k, δ ^ i :=
                mul_le_mul_of_nonneg_left (ih (u ++ [(a, G.percept a b)])) hδ
              linarith
            _ = (∑ b : Fin n, G.predictReal P u b) * ∑ i ∈ Finset.range (k + 1), δ ^ i := by
              rw [Finset.sum_mul]
            _ ≤ 1 * ∑ i ∈ Finset.range (k + 1), δ ^ i :=
              mul_le_mul_of_nonneg_right (finite_predictReal_sum_le G P u) hSnonneg
            _ = ∑ i ∈ Finset.range (k + 1), δ ^ i := one_mul _
        _ = (∑ a : Fin m, (σ u a).toReal) * ∑ i ∈ Finset.range (k + 1), δ ^ i := by
          rw [Finset.sum_mul]
        _ = ∑ i ∈ Finset.range (k + 1), δ ^ i := by rw [hpsum, one_mul]
  have hmain : ∀ k u, u ∈ S → prefixWindow G move σ S u k →
      c * componentFinite G (ofPureOpponent move) σ δ k u ≤
        evidenceReal G P u * G.finiteValue P σ δ k u ∧
      evidenceReal G P u * G.finiteValue P σ δ k u ≤
        c * componentFinite G (ofPureOpponent move) σ δ k u +
          (evidenceReal G P u - c) * ∑ i ∈ Finset.range k, δ ^ i := by
    intro k
    induction k with
    | zero =>
      intro u _ _
      simp [componentFinite, RewardableZeroCounterGame.finiteValue]
    | succ k ih =>
      intro u hu hwu
      have hsum_step : 1 + δ * ∑ i ∈ Finset.range k, δ ^ i = ∑ i ∈ Finset.range (k + 1), δ ^ i := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        simp_rw [← pow_succ']
        ring
      have hSnonneg : 0 ≤ ∑ i ∈ Finset.range (k + 1), δ ^ i :=
        Finset.sum_nonneg fun _ _ => pow_nonneg hδ _
      have hpsum : (∑ a : Fin m, (σ u a).toReal) = 1 := finite_policy_toReal_sum σ u
      have hV_nonneg := (finite_value_bounds G P σ δ hδ hδ1).1
      have hcomp_step : componentFinite G (ofPureOpponent move) σ δ (k + 1) u =
          ∑ a : Fin m, (σ u a).toReal *
            ((G.payoff a (move u) : ℝ) +
              δ * componentFinite G (ofPureOpponent move) σ δ k (finiteChild G u a (move u))) := by
        rw [componentFinite]
        refine Finset.sum_congr rfl fun a _ => congrArg ((σ u a).toReal * ·) ?_
        rw [Finset.sum_eq_single (move u)]
        · simp [ofPureOpponent]
        · intro b _ hne; simp [ofPureOpponent, hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      have hF_step : evidenceReal G P u * G.finiteValue P σ δ (k + 1) u =
          ∑ a : Fin m, (σ u a).toReal *
            ∑ b : Fin n, evidenceReal G P (finiteChild G u a b) *
              ((G.payoff a b : ℝ) + δ * G.finiteValue P σ δ k (finiteChild G u a b)) := by
        rw [RewardableZeroCounterGame.finiteValue, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_left_comm, Finset.mul_sum]
        refine congrArg ((σ u a).toReal * ·) (Finset.sum_congr rfl fun b _ => ?_)
        rw [← mul_assoc, (finite_evidence_step G P u a).1 b]
        rfl
      have haction (a : Fin m) (ha_pos : 0 < σ u a) :
          let c_a := finiteChild G u a (move u)
          c * ((G.payoff a (move u) : ℝ) +
              δ * componentFinite G (ofPureOpponent move) σ δ k c_a) ≤
            ∑ b : Fin n, evidenceReal G P (finiteChild G u a b) *
              ((G.payoff a b : ℝ) + δ * G.finiteValue P σ δ k (finiteChild G u a b)) ∧
          (∑ b : Fin n, evidenceReal G P (finiteChild G u a b) *
              ((G.payoff a b : ℝ) + δ * G.finiteValue P σ δ k (finiteChild G u a b))) ≤
            c * ((G.payoff a (move u) : ℝ) +
              δ * componentFinite G (ofPureOpponent move) σ δ k c_a) +
            (evidenceReal G P u - c) * ∑ i ∈ Finset.range (k + 1), δ ^ i := by
        intro c_a
        have hc_in : c_a ∈ S := hwu u hu List.prefix_rfl (by omega) a ha_pos
        have hwc : prefixWindow G move σ S c_a k := by
          intro x hx hpx hlenx r hr
          have hux : u <+: x := (List.prefix_append u [(a, G.percept a (move u))]).trans hpx
          have hlen' : x.length < u.length + (k + 1) := by
            simp only [c_a, finiteChild, List.length_append, List.length_singleton] at hlenx
            omega
          exact hwu x hx hux hlen' r hr
        have hih := ih c_a hc_in hwc
        have hec : c ≤ evidenceReal G P c_a := hf c_a hc_in
        have hpay_nonneg : 0 ≤ (G.payoff a (move u) : ℝ) := by
          exact_mod_cast G.payoff_nonneg a (move u)
        have hpay_le : (G.payoff a (move u) : ℝ) ≤ 1 := by
          exact_mod_cast G.payoff_le_one a (move u)
        have hlo_main :
            c * ((G.payoff a (move u) : ℝ) +
              δ * componentFinite G (ofPureOpponent move) σ δ k c_a) ≤
            evidenceReal G P c_a *
              ((G.payoff a (move u) : ℝ) + δ * G.finiteValue P σ δ k c_a) := by
          have h1 : c * (G.payoff a (move u) : ℝ) ≤
              evidenceReal G P c_a * (G.payoff a (move u) : ℝ) :=
            mul_le_mul_of_nonneg_right hec hpay_nonneg
          have h2 : c * (δ * componentFinite G (ofPureOpponent move) σ δ k c_a) ≤
              evidenceReal G P c_a * (δ * G.finiteValue P σ δ k c_a) := by
            have := mul_le_mul_of_nonneg_left hih.1 hδ
            linarith
          linarith
        have hlo : c * ((G.payoff a (move u) : ℝ) +
              δ * componentFinite G (ofPureOpponent move) σ δ k c_a) ≤
            ∑ b : Fin n, evidenceReal G P (finiteChild G u a b) *
              ((G.payoff a b : ℝ) + δ * G.finiteValue P σ δ k (finiteChild G u a b)) := by
          refine hlo_main.trans (Finset.single_le_sum
            (f := fun b : Fin n => evidenceReal G P (finiteChild G u a b) *
              ((G.payoff a b : ℝ) + δ * G.finiteValue P σ δ k (finiteChild G u a b)))
            (fun b _ => ?_) (Finset.mem_univ (move u)))
          exact mul_nonneg ENNReal.toReal_nonneg
            (add_nonneg (by exact_mod_cast G.payoff_nonneg a b) (mul_nonneg hδ (hV_nonneg k _)))
        have hhi : (∑ b : Fin n, evidenceReal G P (finiteChild G u a b) *
              ((G.payoff a b : ℝ) + δ * G.finiteValue P σ δ k (finiteChild G u a b))) ≤
            c * ((G.payoff a (move u) : ℝ) +
              δ * componentFinite G (ofPureOpponent move) σ δ k c_a) +
            (evidenceReal G P u - c) * ∑ i ∈ Finset.range (k + 1), δ ^ i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (move u))]
          have hmain_hi :
              evidenceReal G P c_a *
                ((G.payoff a (move u) : ℝ) + δ * G.finiteValue P σ δ k c_a) ≤
              c * ((G.payoff a (move u) : ℝ) +
                δ * componentFinite G (ofPureOpponent move) σ δ k c_a) +
              (evidenceReal G P c_a - c) * ∑ i ∈ Finset.range (k + 1), δ ^ i := by
            have h1 : (evidenceReal G P c_a - c) * (G.payoff a (move u) : ℝ) ≤
                (evidenceReal G P c_a - c) * 1 :=
              mul_le_mul_of_nonneg_left hpay_le (sub_nonneg.mpr hec)
            have h2 := mul_le_mul_of_nonneg_left hih.2 hδ
            nlinarith [hsum_step]
          have hrest_hi :
              (∑ b ∈ Finset.univ.erase (move u), evidenceReal G P (finiteChild G u a b) *
                ((G.payoff a b : ℝ) + δ * G.finiteValue P σ δ k (finiteChild G u a b))) ≤
              (∑ b ∈ Finset.univ.erase (move u), evidenceReal G P (finiteChild G u a b)) *
                ∑ i ∈ Finset.range (k + 1), δ ^ i := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hp1 : (G.payoff a b : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one a b
            have hnext : δ * G.finiteValue P σ δ k (finiteChild G u a b) ≤
                δ * ∑ i ∈ Finset.range k, δ ^ i :=
              mul_le_mul_of_nonneg_left (hV_le_sum k (finiteChild G u a b)) hδ
            linarith
          have hsum_ev :
              (evidenceReal G P c_a - c) +
                ∑ b ∈ Finset.univ.erase (move u), evidenceReal G P (finiteChild G u a b) ≤
              evidenceReal G P u - c := by
            have htot := (finite_evidence_step G P u a).2
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (move u))] at htot
            linarith
          have hmul_ev := mul_le_mul_of_nonneg_right hsum_ev hSnonneg
          linarith
        exact ⟨hlo, hhi⟩
      rw [hcomp_step, hF_step, Finset.mul_sum]
      constructor
      · refine Finset.sum_le_sum fun a _ => ?_
        by_cases hza : σ u a = 0
        · simp [hza]
        · have ha_pos : 0 < σ u a := pos_iff_ne_zero.mpr hza
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (haction a ha_pos).1 ENNReal.toReal_nonneg
      · calc
          _ ≤ ∑ a : Fin m, (σ u a).toReal *
              (c * ((G.payoff a (move u) : ℝ) +
                δ * componentFinite G (ofPureOpponent move) σ δ k (finiteChild G u a (move u))) +
              (evidenceReal G P u - c) * ∑ i ∈ Finset.range (k + 1), δ ^ i) := by
            refine Finset.sum_le_sum fun a _ => ?_
            by_cases hza : σ u a = 0
            · simp [hza]
            · exact mul_le_mul_of_nonneg_left (haction a (pos_iff_ne_zero.mpr hza)).2
                ENNReal.toReal_nonneg
          _ = (∑ a : Fin m, c * ((σ u a).toReal *
                ((G.payoff a (move u) : ℝ) +
                  δ * componentFinite G (ofPureOpponent move) σ δ k
                    (finiteChild G u a (move u))))) +
              (∑ a : Fin m, (σ u a).toReal) *
                ((evidenceReal G P u - c) * ∑ i ∈ Finset.range (k + 1), δ ^ i) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun a _ => by ring
          _ = _ := by rw [hpsum, one_mul]
  have hres := hmain N h hh hw
  have hepos : 0 < evidenceReal G P h := hc.trans_le (hf h hh)
  have hdiv_pos : 0 < (1 - δ) / evidenceReal G P h := div_pos h1d hepos
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hres.1 hdiv_pos.le
    have hlhs : (1 - δ) / evidenceReal G P h *
        (c * componentFinite G (ofPureOpponent move) σ δ N h) =
        c / evidenceReal G P h * replayValue G move σ δ N h := by
      unfold replayValue
      field_simp [hepos.ne']
    have hrhs : (1 - δ) / evidenceReal G P h *
        (evidenceReal G P h * G.finiteValue P σ δ N h) =
        (1 - δ) * G.finiteValue P σ δ N h := by
      field_simp [hepos.ne']
    linarith
  · have h2 := mul_le_mul_of_nonneg_left hres.2 hdiv_pos.le
    have hlhs : (1 - δ) / evidenceReal G P h *
        (evidenceReal G P h * G.finiteValue P σ δ N h) =
        (1 - δ) * G.finiteValue P σ δ N h := by
      field_simp [hepos.ne']
    have hrhs : (1 - δ) / evidenceReal G P h *
        (c * componentFinite G (ofPureOpponent move) σ δ N h +
          (evidenceReal G P h - c) * ∑ i ∈ Finset.range N, δ ^ i) =
        c / evidenceReal G P h * replayValue G move σ δ N h +
          (1 - c / evidenceReal G P h) * (1 - δ ^ N) := by
      unfold replayValue
      rw [← hgeom N]
      field_simp [hepos.ne']
    linarith

/-! ## Section 4: Square truncation compiler, undetected branch, and small-discount branch -/

def finiteMarkerCut {m n : ℕ} (u : Enc m n) : Enc m n :=
  match (List.range u.length).find? (fun i =>
      decide (Games.FullLengthPrior.marker i) && (u[i]?).any (fun r => decide (0 < r.2.2.1))) with
  | none => u
  | some i => u.take i

theorem finiteMarkerCut_computable {m n : ℕ} :
    _root_.Computable (finiteMarkerCut (m := m) (n := n)) := by
  let qualifies (u : Enc m n) (i : ℕ) : Bool :=
    decide (Games.FullLengthPrior.marker i) && (u[i]?).any (fun r => decide (0 < r.2.2.1))
  have hmarker : Primrec (fun i => decide (Games.FullLengthPrior.marker i)) := by
    simpa only [Games.FullLengthPrior.marker, pow_two, id_eq] using
      (Primrec.eq.comp (Primrec.nat_mul.comp Primrec.nat_sqrt Primrec.nat_sqrt) Primrec.id).decide
  have hintPos : Primrec (fun z : ℤ => decide (0 < z)) := by
    have hencode : Primrec (Encodable.encode : ℤ → ℕ) := Primrec.encode
    refine (Primrec.and.comp
      ((Primrec.eq.comp (Primrec.nat_mod.comp hencode (Primrec.const 2))
        (Primrec.const 0)).decide)
      ((Primrec.nat_lt.comp (Primrec.const 0) hencode).decide)).of_eq ?_
    intro z
    cases z with
    | ofNat k =>
      change (decide ((2 * k) % 2 = 0) && decide (0 < 2 * k)) = decide (0 < (k : ℤ))
      have hpos : (0 < 2 * k) ↔ (0 < (k : ℤ)) := by omega
      simp [hpos]
    | negSucc k =>
      change (decide ((2 * k + 1) % 2 = 0) && decide (0 < 2 * k + 1)) =
        decide (0 < Int.negSucc k)
      have hneg : ¬ 0 < Int.negSucc k := by omega
      simp [hneg]
  have hpositive : Primrec (fun r : Fin m × Fin n × RationalCode => decide (0 < r.2.2.1)) :=
    hintPos.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hany : Primrec (fun o : Option (Fin m × Fin n × RationalCode) =>
      o.any (fun r => decide (0 < r.2.2.1))) :=
    (Primrec.option_getD.comp (Primrec.option_map₁ hpositive) (Primrec.const false)).of_eq
      (fun o => by cases o <;> rfl)
  have hqualifies : Primrec₂ qualifies :=
    Primrec.and.comp₂ (hmarker.comp₂ Primrec₂.right) (hany.comp₂ Primrec.list_getElem?)
  have hindex := Primrec.list_findIdx (Primrec.list_range.comp Primrec.list_length) hqualifies
  refine ((Primrec.list_take.comp hindex Primrec.id).of_eq (g := finiteMarkerCut) ?_).to_comp
  intro u
  change u.take ((List.range u.length).findIdx (qualifies u)) =
    match (List.range u.length).find? (qualifies u) with
    | none => u
    | some i => u.take i
  let i := (List.range u.length).findIdx (qualifies u)
  rw [List.find?_eq_getElem?_findIdx]
  change u.take i = match (List.range u.length)[i]? with
    | none => u
    | some j => u.take j
  by_cases hi : i < u.length
  · rw [List.getElem?_range hi]
  · have hle : i ≤ u.length := by simpa [i] using
      (List.findIdx_le_length (xs := List.range u.length) (p := qualifies u))
    have heq : i = u.length := le_antisymm hle (Nat.le_of_not_gt hi)
    simp [heq]

private theorem markerCutTest_false_of_clean_prefix {m n : ℕ}
    {h u : History (Fin m) (Fin n)} (hh : markerClean h) (hu : h <+: u)
    {i : ℕ} (hi : i < h.length) :
    ¬ (decide (Games.FullLengthPrior.marker i) &&
      (u.encode[i]?).any (fun r => decide (0 < r.2.2.1))) := by
  intro htest
  have hm := of_decide_eq_true (Bool.and_eq_true_iff.mp htest).1
  have hreward := hh i h[i] hm (List.getElem?_eq_getElem hi)
  obtain ⟨tail, rfl⟩ := hu
  simpa [History.encode, List.getElem?_map, List.getElem?_append, hi,
    hreward, RationalCode.encode] using (Bool.and_eq_true_iff.mp htest).2

theorem finiteMarkerCut_prefix {m n : ℕ} (h u : History (Fin m) (Fin n))
    (hh : markerClean h) (hu : u <+: h) :
    finiteMarkerCut u.encode = u.encode := by
  have hclean : markerClean u := by
    intro i round hm hround
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hround
    obtain ⟨tail, rfl⟩ := hu
    exact hh i round hm (by simpa [List.getElem?_append, hi] using hround)
  unfold finiteMarkerCut
  rw [List.find?_eq_none.mpr (fun i hi =>
    markerCutTest_false_of_clean_prefix hclean List.prefix_rfl
      (by simpa [History.encode] using List.mem_range.mp hi))]

theorem finiteMarkerCut_after_pos {m n : ℕ} (h : History (Fin m) (Fin n))
    (round : Fin m × Percept (Fin n)) (hh : markerClean h)
    (hm : Games.FullLengthPrior.marker h.length) (hr : 0 < round.2.reward)
    (tail : History (Fin m) (Fin n)) :
    finiteMarkerCut ((h ++ [round]) ++ tail).encode = h.encode := by
  let u := (h ++ [round]) ++ tail
  let test (i : ℕ) := decide (Games.FullLengthPrior.marker i) &&
    (u.encode[i]?).any (fun r => decide (0 < r.2.2.1))
  have hi : h.length < u.encode.length := by simp [u, History.encode]
  have hprefix : h <+: u := ⟨[round] ++ tail, (List.append_assoc h [round] tail).symm⟩
  have hfind : (List.range u.encode.length).find? test = some h.length := by
    refine List.find?_eq_some_iff_getElem.mpr ⟨?_, h.length, by simpa using hi, ?_, ?_⟩
    · have hnum := Rat.num_pos.mpr hr
      simp [test, u, hm, History.encode, List.getElem?_map, List.getElem?_append,
        RationalCode.encode, hnum]
    · simp
    · intro j hj
      simp only [List.getElem_range, Bool.not_eq_true', test]
      exact Bool.eq_false_iff.mpr (markerCutTest_false_of_clean_prefix hh hprefix hj)
  change (match (List.range u.encode.length).find? test with
    | none => u.encode
    | some i => u.encode.take i) = h.encode
  rw [hfind]
  simp [u, History.encode, List.append_assoc]

theorem utm_wrapped_safe_child {m n : ℕ} (U : FinitePrefixFreeUTM m n) (q : List Bool)
    (hq : ∀ p ∈ U.dom, q ++ p ∈ U.dom ∧
      ∀ u : Enc m n, U.eval (q ++ p) u = U.eval p (finiteMarkerCut u))
    (G : RewardableZeroCounterGame m n) (h : History (Fin m) (Fin n))
    (s rStar : Fin m) (b : Fin n)
    (hb : b = G.counterMove s) (hr : 0 < G.payoff rStar b)
    (hclean : markerClean h) (hmarker : Games.FullLengthPrior.marker h.length)
    (p : List Bool) (hp : p ∈ U.dom)
    (hmass : G.historyMass (utmKernel U p) (finiteChild G h s b) = 1) :
    let K := utmKernel U (q ++ p)
    G.historyMass K h = 1 ∧ K.moveMass h b = 1 ∧
      ∀ tail, K.moveMass (finiteChild G h rStar b ++ tail) b = 1 := by
  classical
  subst b
  have hmove (u v : History (Fin m) (Fin n)) (a : Fin n)
      (hcut : finiteMarkerCut u.encode = v.encode) :
      (utmKernel U (q ++ p)).moveMass u a = (utmKernel U p).moveMass v a := by
    simp only [utmKernel, (hq p hp).2, hcut]
  have hmass_eq (u : History (Fin m) (Fin n)) (hu : u <+: h) :
      G.historyMass (utmKernel U (q ++ p)) u = G.historyMass (utmKernel U p) u := by
    induction u using List.reverseRecOn with
    | nil => simp [RewardableZeroCounterGame.historyMass]
    | append_singleton past round ih =>
      have hpast : past <+: h := (List.prefix_append past [round]).trans hu
      simp only [RewardableZeroCounterGame.historyMass, List.reverseRecOn_concat]
      change G.historyMass (utmKernel U (q ++ p)) past * _ =
        G.historyMass (utmKernel U p) past * _
      rw [ih hpast, hmove past past _ (finiteMarkerCut_prefix h past hclean hpast)]
  have hproduct :
      G.historyMass (utmKernel U p) h * (utmKernel U p).moveMass h (G.counterMove s) = 1 := by
    simpa only [finiteChild, RewardableZeroCounterGame.historyMass, List.reverseRecOn_concat,
      RewardableZeroCounterGame.percept, ite_true] using hmass
  have hparent : G.historyMass (utmKernel U p) h = 1 := by
    rcases utmKernel_historyMass_zero_or_one U G p h with hz | ho
    · simp [hz] at hproduct
    · exact ho
  have hnext : (utmKernel U p).moveMass h (G.counterMove s) = 1 := by
    simpa only [hparent, one_mul] using hproduct
  refine ⟨(hmass_eq h List.prefix_rfl).trans hparent, ?_, ?_⟩
  · exact (hmove h h _ (finiteMarkerCut_prefix h h hclean List.prefix_rfl)).trans hnext
  · intro tail
    exact (hmove _ h _
      (finiteMarkerCut_after_pos h (rStar, G.percept rStar (G.counterMove s))
        hclean hmarker hr tail)).trans hnext

theorem componentFinite_wrapped_lower {m n : ℕ} [NeZero m] [NeZero n]
    (G : RewardableZeroCounterGame m n) (K : FiniteOpponentSemimeasure m n)
    (h : History (Fin m) (Fin n)) (rStar : Fin m) (b : Fin n) (μ δ : ℝ)
    (hμ : μ ≤ (G.payoff rStar b : ℝ)) (hk : K.moveMass h b = 1)
    (hpersist : ∀ tail, K.moveMass (finiteChild G h rStar b ++ tail) b = 1)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (N : ℕ) :
    (1 - δ ^ N) * μ ≤ (1 - δ) * componentFinite G K (fun _ => PMF.pure rStar) δ N h := by
  induction N generalizing h with
  | zero => simp [componentFinite]
  | succ N ih =>
    have htail := ih (finiteChild G h rStar b)
      (by simpa only [List.append_nil] using hpersist [])
      (fun tail => by
        simpa only [finiteChild, List.append_assoc, List.cons_append, List.nil_append] using
          hpersist ((rStar, G.percept rStar b) :: tail))
    have hother (b' : Fin n) (hne : b' ≠ b) : K.moveMass h b' = 0 := by
      have hsum : K.moveMass h b' + K.moveMass h b ≤ 1 :=
        (Finset.add_le_sum (f := K.moveMass h) (fun _ _ => zero_le)
          (Finset.mem_univ b') (Finset.mem_univ b) hne).trans (K.mass_le_one h)
      have hmass : K.moveMass h b' + 1 ≤ 0 + 1 := by
        simpa only [hk, zero_add] using hsum
      exact le_antisymm ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hmass) bot_le
    rw [componentFinite, Finset.sum_eq_single_of_mem rStar (Finset.mem_univ rStar)]
    · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
        Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
      · rw [hk, ENNReal.toReal_one, one_mul]
        calc
          (1 - δ ^ (N + 1)) * μ = (1 - δ) * μ + δ * ((1 - δ ^ N) * μ) := by
            rw [pow_succ]
            ring
          _ ≤ (1 - δ) * (G.payoff rStar b : ℝ) +
              δ * ((1 - δ) * componentFinite G K (fun _ => PMF.pure rStar) δ N
                (finiteChild G h rStar b)) :=
            add_le_add (mul_le_mul_of_nonneg_left hμ (sub_nonneg.mpr hδ1.le))
              (mul_le_mul_of_nonneg_left htail hδ)
          _ = _ := by ring
      · intro b' _ hne
        simp only [hother b' hne, ENNReal.toReal_zero, zero_mul]
    · intro a' _ hne
      rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero, zero_mul]

theorem utm_wrapped_marker_value_lower {m n : ℕ} [NeZero m] [NeZero n]
    (U : FinitePrefixFreeUTM m n) (kraft : PrefixFreeKraft U.dom) (q : List Bool)
    (hq : ∀ p ∈ U.dom, q ++ p ∈ U.dom ∧
      ∀ u : Enc m n, U.eval (q ++ p) u = U.eval p (finiteMarkerCut u))
    (G : RewardableZeroCounterGame m n) (h : History (Fin m) (Fin n))
    (s rStar : Fin m) (b : Fin n) (μ : ℝ)
    (hμ0 : 0 < μ) (hμ : μ ≤ (G.payoff rStar b : ℝ))
    (hb : b = G.counterMove s)
    (hclean : markerClean h) (hmarker : Games.FullLengthPrior.marker h.length)
    (he : 0 < evidenceReal G (utmPrior U kraft) h)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    let P := utmPrior U kraft
    ((2 : ℝ) ^ q.length)⁻¹ * μ * (evidenceReal G P (finiteChild G h s b) / evidenceReal G P h) ≤
      G.normalizedValue P (fun _ => PMF.pure rStar) δ h := by
  classical
  let P := utmPrior U kraft
  let factor := ((2 : ℝ) ^ q.length)⁻¹
  let wrap (p : List Bool) := q ++ p
  have hwrap : Function.Injective wrap := List.append_right_injective q
  let ρ : Policy (Fin m) (Fin n) := fun _ => PMF.pure rStar
  let u := finiteChild G h s b
  let e := evidenceReal G P h
  let w (p : List Bool) := (P.weight p * G.historyMass (P.kernel p) u).toReal
  have hw : HasSum w (evidenceReal G P u) := by
    have hfin : G.evidence P u ≠ ⊤ :=
      ((finite_evidence_le_one G P u).trans_lt ENNReal.one_lt_top).ne
    change HasSum w (∑' p, P.weight p * G.historyMass (P.kernel p) u).toReal
    rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin)]
    exact ENNReal.hasSum_toReal hfin
  have hreward : 0 < G.payoff rStar b := by
    exact_mod_cast hμ0.trans_le hμ
  have hdiscount : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hfactor : 0 ≤ factor := by positivity
  have hfinite (N : ℕ) :
      factor * ((1 - δ ^ N) * μ) * evidenceReal G P u ≤
        e * G.normalizedValue P ρ δ h := by
    let f (p : List Bool) :=
      (P.weight p * G.historyMass (P.kernel p) h).toReal *
        ((1 - δ) * componentFinite G (P.kernel p) ρ δ N h)
    have hsum : HasSum f (e * ((1 - δ) * G.finiteValue P ρ δ N h)) := by
      simpa only [f, e, mul_left_comm (1 - δ)] using
        (weighted_finiteValue_eq G P ρ δ hδ hδ1 N h).mul_left (1 - δ)
    have hf (p : List Bool) : 0 ≤ f p :=
      mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg hdiscount (component_finite_bound G (P.kernel p) ρ δ hδ hδ1 N h).1)
    have hpoint (p : List Bool) : factor * ((1 - δ ^ N) * μ) * w p ≤ f (wrap p) := by
      by_cases hp : p ∈ U.dom
      · rcases utmKernel_historyMass_zero_or_one U G p u with hz | ho
        · change G.historyMass (P.kernel p) u = 0 at hz
          simpa only [w, hz, mul_zero, ENNReal.toReal_zero] using hf (wrap p)
        obtain ⟨hm, hk, hpersist⟩ :=
          utm_wrapped_safe_child U q hq G h s rStar b hb hreward hclean hmarker p hp ho
        have hlower :=
          componentFinite_wrapped_lower G (P.kernel (wrap p)) h rStar b μ δ
            hμ hk hpersist hδ hδ1 N
        have hweight :
            (P.weight (wrap p) * G.historyMass (P.kernel (wrap p)) h).toReal = factor * w p := by
          change (prefixWeight U.dom (q ++ p) *
            G.historyMass (utmKernel U (q ++ p)) h).toReal =
              factor * (prefixWeight U.dom p * G.historyMass (utmKernel U p) u).toReal
          simp only [hm, ho, mul_one, prefixWeight, hp, (hq p hp).1, ite_true]
          dsimp only [factor]
          rw [List.length_append, ENNReal.toReal_inv, ENNReal.toReal_pow,
            ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, pow_add, mul_inv]
        change _ ≤ (P.weight (wrap p) * G.historyMass (P.kernel (wrap p)) h).toReal * _
        rw [hweight, mul_right_comm factor]
        exact mul_le_mul_of_nonneg_left hlower (mul_nonneg hfactor ENNReal.toReal_nonneg)
      · have hz : P.weight p = 0 := by simp [P, utmPrior, prefixWeight, hp]
        simpa only [w, hz, zero_mul, ENNReal.toReal_zero, mul_zero] using hf (wrap p)
    have hscaled := hw.mul_left (factor * ((1 - δ ^ N) * μ))
    calc
      _ = ∑' p, (factor * ((1 - δ ^ N) * μ)) * w p := hscaled.tsum_eq.symm
      _ ≤ ∑' p, f (wrap p) :=
        hscaled.summable.tsum_le_tsum hpoint (hsum.summable.comp_injective hwrap)
      _ ≤ ∑' p, f p := tsum_comp_le_tsum_of_inj hsum.summable hf hwrap
      _ = e * ((1 - δ) * G.finiteValue P ρ δ N h) := hsum.tsum_eq
      _ ≤ e * G.normalizedValue P ρ δ h :=
        mul_le_mul_of_nonneg_left (finite_to_infinite_window G P ρ δ hδ hδ1 N h).1 he.le
  have hlim : Tendsto (fun N : ℕ => factor * ((1 - δ ^ N) * μ) * evidenceReal G P u)
      atTop (𝓝 (factor * μ * evidenceReal G P u)) := by
    simpa only [sub_zero, one_mul] using
      ((((tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ1).const_sub (1 : ℝ)).mul_const
        μ).const_mul factor).mul_const (evidenceReal G P u)
  have hbound := le_of_tendsto' hlim hfinite
  change factor * μ * (evidenceReal G P u / e) ≤ G.normalizedValue P ρ δ h
  rw [← mul_div_assoc]
  exact (div_le_iff₀ he).mpr (by simpa only [mul_comm e] using hbound)

theorem undetected_safe_value {m n : ℕ} [NeZero m] [NeZero n]
    (G : RewardableZeroCounterGame m n) {Index : Type*} (P : FiniteSemimeasurePrior m n Index)
    (π : Policy (Fin m) (Fin n)) (select : Enc m n → Fin m) (base : Enc m n → Fin n)
    (detect : Enc m n → Bool) (bestAct : Enc m n → Fin m) (bestOpp : Enc m n → Fin n)
    (h : History (Fin m) (Fin n)) (j : ℕ) (c τ a δ : ℝ)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hτ : 0 < τ) (ha : 0 < a)
    (hbase : ∀ w, detect w.encode = false → stageReward G π w (base w.encode) ≤ 2 * τ + a) :
    let move := fun w : History (Fin m) (Fin n) =>
      blockReplay G select base detect bestAct bestOpp w.encode
    let s := select h.encode
    let hSafe := finiteChild G h s (move h)
    0 < c →
    (∀ w, MarkerTree G π select move w → c ≤ evidenceReal G P w) →
    MarkerTree G π select move h → MarkerTree G π select move hSafe →
    1 ≤ j → h.length = j ^ 2 →
    1 - a < c / evidenceReal G P h → δ ^ j < a →
    (∀ u, MarkerTree G π select move u → hSafe <+: u → u.length ≤ j ^ 2 + j →
      detect u.encode = false) →
    G.normalizedValue P (ChronologicalPrior.forceAction π h s) δ h < 2 * τ + 3 * a := by
  classical
  intro move s hSafe hc hf hh hsafe hj hlen hratio htail hdetect
  let σ := ChronologicalPrior.forceAction π h s
  let S : Set (History (Fin m) (Fin n)) :=
    {u | MarkerTree G π select move u ∧ (u = h ∨ hSafe <+: u)}
  have hSafeLen : hSafe.length = j ^ 2 + 1 := by
    simp [hSafe, finiteChild, hlen]
  have hσRoot : σ h = PMF.pure s := by simp [σ, ChronologicalPrior.forceAction]
  have hσLater {u : History (Fin m) (Fin n)} (hp : hSafe <+: u) : σ u = π u := by
    have hne : u ≠ h := by
      have hle := hp.length_le
      intro heq
      simp [heq, hlen, hSafeLen] at hle
    simp [σ, ChronologicalPrior.forceAction, hne]
  have hmarker : Games.FullLengthPrior.marker h.length := by
    simp [Games.FullLengthPrior.marker, hlen, Nat.sqrt_eq']
  have hzero : (G.payoff s (move h) : ℝ) = 0 := by
    change (G.payoff s (blockReplay G select base detect bestAct bestOpp h.encode) : ℝ) = 0
    rw [block_replay_at_marker G select base detect bestAct bestOpp h.encode
      (by simpa [History.encode] using hmarker)]
    exact_mod_cast G.counter_zero s
  have laterMarker {u : History (Fin m) (Fin n)} (hp : hSafe <+: u)
      (hul : u.length ≤ j ^ 2 + j) : Nat.sqrt u.length = j := by
    have hlo := hp.length_le
    rw [hSafeLen] at hlo
    exact (Nat.eq_sqrt'.2 ⟨by omega, by nlinarith⟩).symm
  have laterNotMarker {u : History (Fin m) (Fin n)} (hp : hSafe <+: u)
      (hul : u.length ≤ j ^ 2 + j) : ¬ Games.FullLengthPrior.marker u.length := by
    have hlo := hp.length_le
    rw [hSafeLen] at hlo
    unfold Games.FullLengthPrior.marker
    rw [laterMarker hp hul]
    omega
  have treePrefix {u w : History (Fin m) (Fin n)} (hw : MarkerTree G π select move w)
      (hp : u <+: w) : MarkerTree G π select move u := by
    induction hw with
    | root =>
      have heq : u = [] := List.eq_nil_of_length_eq_zero (by simpa using hp.length_le)
      exact heq ▸ MarkerTree.root
    | @next past r hpast hr hm ih =>
      rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append past
        [(r, G.percept r (move past))]) with hpre | hpre
      · exact ih hpre
      · have hlo := hpre.length_le
        have hhi := hp.length_le
        simp only [finiteChild, List.length_append, List.length_singleton] at hhi
        rcases Nat.eq_or_lt_of_le hlo with hEq | hLt
        · exact (List.IsPrefix.eq_of_length hpre hEq) ▸ hpast
        · have hEq : u.length = (finiteChild G past r (move past)).length := by
            simp [finiteChild]
            omega
          rw [List.IsPrefix.eq_of_length hp hEq]
          exact MarkerTree.next hpast hr hm
  have laterMove {u : History (Fin m) (Fin n)} (hu : MarkerTree G π select move u)
      (hp : hSafe <+: u) (hul : u.length ≤ j ^ 2 + j) : move u = base u.encode := by
    have hel : u.encode.length = u.length := by simp [History.encode]
    have hfirst : firstDetection detect u.encode = none := by
      unfold firstDetection
      dsimp only
      rw [hel, laterMarker hp hul]
      apply List.find?_eq_none.mpr
      intro k hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
      have hi' := List.mem_range.mp hi
      have hik : j ^ 2 + i + 1 ≤ u.length := by omega
      have htake : (u.take (j ^ 2 + i + 1)).length = j ^ 2 + i + 1 := by
        simp [List.length_take, hik]
      have hpTake : hSafe <+: u.take (j ^ 2 + i + 1) := by
        exact List.prefix_take_iff.mpr ⟨hp, by omega⟩
      have htree : MarkerTree G π select move (u.take (j ^ 2 + i + 1)) :=
        treePrefix hu (List.take_prefix _ _)
      simpa [History.encode, ← List.map_take] using
        hdetect _ htree hpTake (by omega)
    change blockReplay G select base detect bestAct bestOpp u.encode = base u.encode
    simp [blockReplay, hel, laterNotMarker hp hul, hfirst]
  have hclosed : prefixWindow G move σ S h (j + 1) := by
    intro u hu _ hul r hr
    rcases hu.2 with heq | hp
    · subst u
      have hrs : r = s := by
        by_contra hne
        rw [hσRoot, PMF.pure_apply_of_ne _ _ hne] at hr
        exact (lt_irrefl 0) hr
      subst r
      exact ⟨hsafe, Or.inr List.prefix_rfl⟩
    · have hnot := laterNotMarker hp (by omega)
      exact ⟨MarkerTree.next hu.1 (hσLater hp ▸ hr) (fun hm => (hnot hm).elim),
        Or.inr (hp.trans (List.prefix_append _ _))⟩
  let B := 2 * τ + a
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hstage (u : History (Fin m) (Fin n)) (hu : u ∈ S)
      (hul : u.length ≤ j ^ 2 + j) : stageReward G σ u (move u) ≤ B := by
    rcases hu.2 with heq | hp
    · subst u
      simpa [stageReward, hσRoot, PMF.pure_apply, apply_ite, hzero] using hB
    · simpa only [stageReward, hσLater hp, laterMove hu.1 hp hul] using
        hbase u (hdetect u hu.1 hp hul)
  let e := evidenceReal G P
  let F (N : ℕ) (u : History (Fin m) (Fin n)) := (1 - δ) * G.finiteValue P σ δ N u
  have hd : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hcap (N : ℕ) (u : History (Fin m) (Fin n)) : F N u ≤ 1 := by
    refine (finite_to_infinite_window G P σ δ hδ hδ1 N u).1.trans ?_
    simpa [RewardableZeroCounterGame.finiteValue] using
      (finite_to_infinite_window G P σ δ hδ hδ1 0 u).2
  have hePos {u} (hu : u ∈ S) : 0 < e u := hc.trans_le (hf u hu.1)
  have heChild {u} (hu : u ∈ S) (r : Fin m) (b : Fin n) :
      e (finiteChild G u r b) = e u * G.predictReal P u b := by
    have hne : G.evidence P u ≠ 0 := by
      intro hz
      have hpos := hePos hu
      simp [e, evidenceReal, hz] at hpos
    have htop : G.evidence P u ≠ ⊤ :=
      ((finite_evidence_le_one G P u).trans_lt ENNReal.one_lt_top).ne
    have hchild : G.evidence P (finiteChild G u r b) = G.nextMass P u b := by
      simp [RewardableZeroCounterGame.evidence, RewardableZeroCounterGame.nextMass,
        RewardableZeroCounterGame.historyMass, RewardableZeroCounterGame.percept, finiteChild,
        mul_assoc]
    simp only [e, evidenceReal, RewardableZeroCounterGame.predictReal, ← ENNReal.toReal_mul, hchild]
    rw [mul_comm, ENNReal.div_mul_cancel hne htop]
  -- The replay child retains at least c evidence. Bound its share by B and the
  -- remaining evidence by the global normalized payoff cap.
  have hrec (N : ℕ) (u : History (Fin m) (Fin n)) (hu : u ∈ S)
      (hp : h <+: u) (hul : u.length + N ≤ h.length + (j + 1)) :
      e u * F N u ≤ c * B + (e u - c) := by
    induction N generalizing u with
    | zero =>
      simpa [F, RewardableZeroCounterGame.finiteValue] using
        add_nonneg (mul_nonneg hc.le hB) (sub_nonneg.mpr (hf u hu.1))
    | succ N ih =>
      let payoff (r : Fin m) (b : Fin n) :=
        (1 - δ) * (G.payoff r b : ℝ) + δ * F N (finiteChild G u r b)
      have hstep : e u * F (N + 1) u =
          ∑ r : Fin m, (σ u r).toReal * ∑ b : Fin n, e (finiteChild G u r b) * payoff r b := by
        dsimp only [F, payoff]
        rw [RewardableZeroCounterGame.finiteValue]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro b _
        rw [heChild hu]
        unfold finiteChild
        ring
      rw [hstep]
      have haction (r : Fin m) (hr : 0 < σ u r) :
          (∑ b : Fin n, e (finiteChild G u r b) * payoff r b) ≤
            e u - c + c * ((1 - δ) * (G.payoff r (move u) : ℝ) + δ * B) := by
        let b₀ := move u
        let u₀ := finiteChild G u r b₀
        have hu₀ : u₀ ∈ S := hclosed u hu hp (by omega) r hr
        have hgain := ih u₀ hu₀ (hp.trans (List.prefix_append _ _))
          (by simp [u₀, finiteChild]; omega)
        have hsum : (∑ b : Fin n, e (finiteChild G u r b)) ≤ e u := by
          simp_rw [heChild hu]
          rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right (hePos hu).le (finite_predictReal_sum_le G P u)
        have hpayoff (b : Fin n) : (G.payoff r b : ℝ) ≤ 1 := by
          exact_mod_cast G.payoff_le_one r b
        have hterm (b : Fin n) :
            e (finiteChild G u r b) * payoff r b ≤ e (finiteChild G u r b) +
              (if b = b₀ then c * ((1 - δ) * (G.payoff r b₀ : ℝ) + δ * B) - c else 0) := by
          by_cases hb : b = b₀
          · subst b
            rw [ite_eq_left rfl]
            have hreward := mul_le_mul_of_nonneg_left (hpayoff b₀)
              (mul_nonneg (sub_nonneg.mpr (hf u₀ hu₀.1)) hd)
            have hfuture := mul_le_mul_of_nonneg_left hgain hδ
            change e u₀ * ((1 - δ) * (G.payoff r b₀ : ℝ) + δ * F N u₀) ≤ _
            nlinarith only [hreward, hfuture]
          · rw [ite_eq_right hb, add_zero]
            apply mul_le_of_le_one_right ENNReal.toReal_nonneg
            exact (add_le_add (mul_le_mul_of_nonneg_left (hpayoff b) hd)
              (mul_le_mul_of_nonneg_left (hcap N _) hδ)).trans_eq (by ring)
        calc
          _ ≤ ∑ b : Fin n, (e (finiteChild G u r b) +
                (if b = b₀ then c * ((1 - δ) * (G.payoff r b₀ : ℝ) + δ * B) - c else 0)) :=
            Finset.sum_le_sum fun b _ => hterm b
          _ = (∑ b : Fin n, e (finiteChild G u r b)) +
                (c * ((1 - δ) * (G.payoff r b₀ : ℝ) + δ * B) - c) := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          _ ≤ _ := by linarith
      calc
        _ ≤ ∑ r : Fin m, (σ u r).toReal *
            (e u - c + c * ((1 - δ) * (G.payoff r (move u) : ℝ) + δ * B)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          by_cases hr : 0 < σ u r
          · exact mul_le_mul_of_nonneg_left (haction r hr) ENNReal.toReal_nonneg
          · simp [le_antisymm (le_of_not_gt hr) bot_le]
        _ = e u - c + c * ((1 - δ) * stageReward G σ u (move u) + δ * B) := by
          have hconst (x : ℝ) : (∑ r : Fin m, (σ u r).toReal * x) = x := by
            rw [← Finset.sum_mul, finite_policy_toReal_sum, one_mul]
          have hreward : (∑ r : Fin m, (σ u r).toReal *
              (c * ((1 - δ) * (G.payoff r (move u) : ℝ)))) =
              c * ((1 - δ) * stageReward G σ u (move u)) := by
            simp only [stageReward, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by ring
          rw [Finset.sum_congr rfl (fun r (_ : r ∈ Finset.univ) => mul_add _ _ _),
            Finset.sum_add_distrib, hconst]
          simp only [mul_add, Finset.sum_add_distrib, hreward, hconst]
        _ ≤ _ := by
          have hstage' := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hstage u hu (by omega)) hd) hc.le
          nlinarith only [hstage']
  have hhS : h ∈ S := ⟨hh, Or.inl rfl⟩
  let β := c / e h
  have hβ₁ : β ≤ 1 := (div_le_one (hePos hhS)).2 (hf h hh)
  have htail' : δ ^ (j + 1) < a :=
    (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hδ j) hδ1.le :
      δ ^ (j + 1) ≤ δ ^ j).trans_lt htail
  have hfinite : F (j + 1) h ≤ β * B + (1 - β) := by
    have hbound := le_div_iff₀ (hePos hhS) |>.2
      ((mul_comm _ _).trans_le (hrec (j + 1) h hhS List.prefix_rfl le_rfl))
    convert hbound using 1
    dsimp only [β]
    field_simp [(hePos hhS).ne']
  calc
    G.normalizedValue P σ δ h ≤ F (j + 1) h + δ ^ (j + 1) :=
      (finite_to_infinite_window G P σ δ hδ hδ1 (j + 1) h).2
    _ ≤ B + (1 - β) + δ ^ (j + 1) :=
      add_le_add (hfinite.trans (add_le_add (mul_le_of_le_one_left hB hβ₁) le_rfl)) le_rfl
    _ < 2 * τ + 3 * a := by
      change 1 - a < β at hratio
      dsimp only [B]
      linarith

theorem small_discount_marker_gain {m n : ℕ} [NeZero m] [NeZero n]
    (G : RewardableZeroCounterGame m n) {Index : Type*} (P : FiniteSemimeasurePrior m n Index)
    (π : Policy (Fin m) (Fin n)) (select : Enc m n → Fin m)
    (move : History (Fin m) (Fin n) → Fin n)
    (h : History (Fin m) (Fin n)) (c μ a δ : ℝ)
    (hδ : 0 ≤ δ) (hδle : δ ≤ μ / 8) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (ha : 0 < a) (haμ : a ≤ μ / 16384)
    (s rStar : Fin m) (hs : s = select h.encode) (hmove : move h = G.counterMove s)
    (hbest : μ ≤ (G.payoff rStar (G.counterMove s) : ℝ))
    (hc : 0 < c) (he : 0 < evidenceReal G P h)
    (hcSafe : c ≤ evidenceReal G P (finiteChild G h s (move h)))
    (hratio : 1 - a < c / evidenceReal G P h) :
    μ / 2 <
      G.normalizedValue P (fun _ => PMF.pure rStar) δ h -
        G.normalizedValue P (ChronologicalPrior.forceAction π h s) δ h := by
  classical
  let b₀ := move h
  let p := G.predictReal P h
  have hp_nonneg (b : Fin n) : 0 ≤ p b := ENNReal.toReal_nonneg
  have hp_sum : (∑ b : Fin n, p b) ≤ 1 := finite_predictReal_sum_le G P h
  have hp_le : p b₀ ≤ 1 :=
    (Finset.single_le_sum (fun b _ => hp_nonneg b) (Finset.mem_univ b₀)).trans hp_sum
  have hmass : evidenceReal G P h * p b₀ =
      evidenceReal G P (finiteChild G h s b₀) := by
    have hne : G.evidence P h ≠ 0 := by
      intro hz
      simp [evidenceReal, hz] at he
    have htop : G.evidence P h ≠ ⊤ :=
      ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne
    have hchild : G.evidence P (finiteChild G h s b₀) = G.nextMass P h b₀ := by
      simp [RewardableZeroCounterGame.evidence, RewardableZeroCounterGame.nextMass,
        RewardableZeroCounterGame.historyMass, RewardableZeroCounterGame.percept, finiteChild,
        mul_assoc]
    simp only [p, evidenceReal, RewardableZeroCounterGame.predictReal,
      ← ENNReal.toReal_mul, hchild]
    rw [mul_comm, ENNReal.div_mul_cancel hne htop]
  have hp_ratio : c / evidenceReal G P h ≤ p b₀ :=
    (div_le_iff₀ he).2 (by simpa only [mul_comm (p b₀), hmass] using hcSafe)
  have hp_large : 1 - a < p b₀ := hratio.trans_le hp_ratio
  have hp_pos : 0 < p b₀ := (div_pos hc he).trans_le hp_ratio
  have hδ1 : δ < 1 := by linarith
  have hd : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hone (σ : Policy (Fin m) (Fin n)) (r : Fin m) (hσ : σ h = PMF.pure r) :
      G.finiteValue P σ δ 1 h = ∑ b : Fin n, p b * (G.payoff r b : ℝ) := by
    rw [RewardableZeroCounterGame.finiteValue, hσ,
      Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
    · simp [RewardableZeroCounterGame.finiteValue, p]
    · intro t _ hne
      rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero, zero_mul]
  have hreward : p b₀ * μ ≤ ∑ b : Fin n, p b * (G.payoff rStar b : ℝ) :=
    (mul_le_mul_of_nonneg_left (by simpa [b₀, hmove] using hbest) hp_pos.le).trans
      (Finset.single_le_sum
        (fun b _ => mul_nonneg (hp_nonneg b) (by exact_mod_cast G.payoff_nonneg rStar b))
        (Finset.mem_univ b₀))
  have hzero : (G.payoff s b₀ : ℝ) = 0 := by simp [b₀, hmove, hs, G.counter_zero]
  have hcost : (∑ b : Fin n, p b * (G.payoff s b : ℝ)) ≤ 1 - p b₀ := by
    have hterm (b : Fin n) : p b * (G.payoff s b : ℝ) ≤
        p b - (if b = b₀ then p b₀ else 0) := by
      by_cases hb : b = b₀
      · subst b
        simp [hzero]
      · simpa [hb] using
          mul_le_of_le_one_right (hp_nonneg b) (show (G.payoff s b : ℝ) ≤ 1 by
            exact_mod_cast G.payoff_le_one s b)
    calc
      _ ≤ ∑ b : Fin n, (p b - (if b = b₀ then p b₀ else 0)) :=
        Finset.sum_le_sum fun b _ => hterm b
      _ = (∑ b : Fin n, p b) - p b₀ := by simp [Finset.sum_sub_distrib]
      _ ≤ _ := sub_le_sub_right hp_sum _
  have hlower : (1 - δ) * (p b₀ * μ) ≤
      G.normalizedValue P (fun _ => PMF.pure rStar) δ h := by
    have hw := (finite_to_infinite_window G P (fun _ => PMF.pure rStar) δ hδ hδ1 1 h).1
    rw [hone _ rStar rfl] at hw
    exact (mul_le_mul_of_nonneg_left hreward hd).trans hw
  have hupper : G.normalizedValue P (ChronologicalPrior.forceAction π h s) δ h ≤
      1 - p b₀ + δ := by
    let σ := ChronologicalPrior.forceAction π h s
    have hσ : σ h = PMF.pure s := by simp [σ, ChronologicalPrior.forceAction]
    have hw := (finite_to_infinite_window G P σ δ hδ hδ1 1 h).2
    rw [hone σ s hσ, pow_one] at hw
    exact hw.trans (add_le_add ((mul_le_mul_of_nonneg_left hcost hd).trans
      (mul_le_of_le_one_left (sub_nonneg.mpr hp_le) (by linarith))) le_rfl)
  have hp_min : 7 / 8 ≤ p b₀ := by linarith
  have hd_min : 7 / 8 ≤ 1 - δ := by linarith
  have hguarantee : (7 / 8 : ℝ) * (7 / 8) * μ ≤ (1 - δ) * (p b₀ * μ) := by
    rw [mul_assoc]
    exact mul_le_mul hd_min (mul_le_mul_of_nonneg_right hp_min hμ0.le)
      (mul_nonneg (by norm_num) hμ0.le) hd
  linarith [hguarantee.trans hlower]

/-! ## Section 5: Detected window (δ ≥ μ / 8) and main dichotomy -/

theorem detected_block_rules {m n : ℕ} (_G : RewardableZeroCounterGame m n)
    (detect : Enc m n → Bool) (u : History (Fin m) (Fin n)) (j : ℕ)
    (hu : j ^ 2 < u.length ∧ u.length ≤ j ^ 2 + j) (hd : detect u.encode = true)
    (hfirst : ∀ i, j ^ 2 < i → i < u.length → detect (History.encode (u.take i)) = false) :
    ∀ w : History (Fin m) (Fin n), u <+: w → w.length < (j + 1) ^ 2 →
      firstDetection detect w.encode = some u.length := by
  intro w hp hw
  have hlen : u.length ≤ w.length := hp.length_le
  have hsqrt : Nat.sqrt w.length = j :=
    (Nat.eq_sqrt'.2 ⟨hu.1.le.trans hlen, hw⟩).symm
  have htake (i : ℕ) (hi : i ≤ u.length) :
      w.encode.take i = History.encode (u.take i) := by
    obtain ⟨tail, rfl⟩ := hp
    simp only [History.encode, ← List.map_take, List.take_append_of_le_length hi]
  let k := u.length - j ^ 2 - 1
  have hk : j ^ 2 + k + 1 = u.length := by dsimp [k]; omega
  have hkLt : k < min (w.length - j ^ 2) j := by omega
  unfold firstDetection
  dsimp only
  rw [show w.encode.length = w.length by simp [History.encode], hsqrt]
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨?_, k, by simpa using hkLt, ?_, ?_⟩
  · simpa only [htake _ le_rfl, List.take_length] using hd
  · simpa only [List.getElem_map, List.getElem_range] using hk
  · intro i hi
    simp only [List.getElem_map, List.getElem_range]
    rw [htake _ (by omega), hfirst _ (by omega) (by omega)]
    rfl

theorem detected_replay_gain {m n : ℕ} [NeZero m] [NeZero n]
    (G : RewardableZeroCounterGame m n) (π : Policy (Fin m) (Fin n))
    (select : Enc m n → Fin m) (base : Enc m n → Fin n)
    (detect : Enc m n → Bool) (bestAct : Enc m n → Fin m) (bestOpp : Enc m n → Fin n)
    (cert : History (Fin m) (Fin n) → Finset (Fin m))
    (u : History (Fin m) (Fin n)) (j : ℕ) (v γ τ a θ δ d : ℝ)
    (hd : 0 < d) (hδ : d ≤ δ) (hδ1 : δ < 1) (ha : 0 < a)
    (hγ : 0 < γ) (hγa : a ≤ γ / 2) (hθ : θ = 4 * a) (hprod : d * τ * γ / 128 = a) (_hv0 : 0 ≤ v)
    (hbase : ∀ w, stageReward G π w (base w.encode) ≤ v + a)
    (hrew : ∀ w : History (Fin m) (Fin n),
      v + γ ≤ (G.payoff (bestAct w.encode) (bestOpp w.encode) : ℝ))
    (hcert : ∀ w, ∀ r ∈ cert w,
      (G.payoff r (bestOpp w.encode) : ℝ) ≤ (G.payoff (bestAct w.encode) (bestOpp w.encode) : ℝ))
    (hmiss : ∀ w, (∑ r ∈ Finset.univ \ cert w, (π w r).toReal) ≤ θ)
    (hminor : (π u (bestAct u.encode)).toReal ≤ 1 - 3 / 4 * τ)
    (huLo : j ^ 2 < u.length) (huHi : u.length ≤ j ^ 2 + j)
    (htail : δ ^ j < a) (ha_half : a ≤ 1 / 2)
    (hfirst : ∀ w : History (Fin m) (Fin n), u <+: w → w.length < (j + 1) ^ 2 →
      firstDetection detect w.encode = some u.length) :
    let move := fun w : History (Fin m) (Fin n) =>
      blockReplay G select base detect bestAct bestOpp w.encode
    let ρ : Policy (Fin m) (Fin n) := fun w => PMF.pure (bestAct w.encode)
    let D := (j + 1) ^ 2 - u.length
    12 * a ≤ replayValue G move ρ δ D u - replayValue G move π δ D u := by
  intro move ρ D
  have hδ0 : 0 ≤ δ := hd.le.trans hδ
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  have hnot_marker (w : History (Fin m) (Fin n)) (hlo : j ^ 2 < w.length)
      (hhi : w.length < (j + 1) ^ 2) : ¬ Games.FullLengthPrior.marker w.length := by
    intro hm
    have hsq : Nat.sqrt w.length = j := (Nat.eq_sqrt'.2 ⟨hlo.le, hhi⟩).symm
    unfold Games.FullLengthPrior.marker at hm
    rw [hsq] at hm
    omega
  have hmove_aligned (w : History (Fin m) (Fin n)) (hp : u <+: w)
      (hhi : w.length < (j + 1) ^ 2) (hal : aligned bestAct u.length w.encode = true) :
      move w = bestOpp w.encode := by
    have hlo : j ^ 2 < w.length := huLo.trans_le hp.length_le
    dsimp only [move, blockReplay]
    rw [show w.encode.length = w.length by simp [History.encode]]
    simp [hnot_marker w hlo hhi, hfirst w hp hhi, hal]
  have hmove_unaligned (w : History (Fin m) (Fin n)) (hp : u <+: w)
      (hhi : w.length < (j + 1) ^ 2) (hal : aligned bestAct u.length w.encode = false) :
      move w = base w.encode := by
    have hlo : j ^ 2 < w.length := huLo.trans_le hp.length_le
    dsimp only [move, blockReplay]
    rw [show w.encode.length = w.length by simp [History.encode]]
    simp [hnot_marker w hlo hhi, hfirst w hp hhi, hal]
  have haligned_u : aligned bestAct u.length u.encode = true := by
    unfold aligned
    rw [List.all_eq_true]
    intro i hi
    simp only [List.mem_range, History.encode, List.length_map] at hi
    simp [hi]
  have haligned_step (w : History (Fin m) (Fin n)) (r : Fin m) (b : Fin n)
      (hlen : u.length ≤ w.length) :
      aligned bestAct u.length (finiteChild G w r b).encode =
        (aligned bestAct u.length w.encode && (r == bestAct w.encode)) := by
    have hclen : (finiteChild G w r b).encode.length = w.length + 1 := by
      simp [finiteChild, History.encode]
    have hwlen : w.encode.length = w.length := by simp [History.encode]
    have hce : (finiteChild G w r b).encode =
        w.encode ++ [(r, b, RationalCode.encode (G.payoff r b))] := by
      simp [finiteChild, History.encode, RewardableZeroCounterGame.percept]
    unfold aligned
    rw [hclen, hwlen, List.range_succ, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true]
    have hpref : (List.range w.length).all (fun i =>
        decide (i < u.length) ||
          ((finiteChild G w r b).encode[i]?).any
            (fun x => x.1 == bestAct ((finiteChild G w r b).encode.take i))) =
        (List.range w.length).all (fun i =>
          decide (i < u.length) ||
            (w.encode[i]?).any (fun x => x.1 == bestAct (w.encode.take i))) := by
      refine Bool.eq_iff_iff.mpr ?_
      simp only [List.all_eq_true, List.mem_range]
      refine forall_congr' fun i => imp_congr_right fun hil => ?_
      have hget : (finiteChild G w r b).encode[i]? = w.encode[i]? := by
        rw [hce, List.getElem?_append_left (by omega)]
      have htake : (finiteChild G w r b).encode.take i = w.encode.take i := by
        rw [hce, List.take_append_of_le_length (by omega)]
      rw [hget, htake]
    have hlast : (decide (w.length < u.length) ||
        ((finiteChild G w r b).encode[w.length]?).any
          (fun x => x.1 == bestAct ((finiteChild G w r b).encode.take w.length))) =
        (r == bestAct w.encode) := by
      have hnotlt : ¬ w.length < u.length := by omega
      have hget : (finiteChild G w r b).encode[w.length]? =
          some (r, b, RationalCode.encode (G.payoff r b)) := by
        rw [hce, List.getElem?_append_right (by omega)]
        simp [hwlen]
      have htake : (finiteChild G w r b).encode.take w.length = w.encode := by
        rw [hce, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      simp [hnotlt, hget, htake]
    rw [hpref, hlast]
  have hreplay_step (σ : Policy (Fin m) (Fin n)) (k : ℕ) (w : History (Fin m) (Fin n)) :
      replayValue G move σ δ (k + 1) w =
        ∑ r : Fin m, (σ w r).toReal *
          ((1 - δ) * (G.payoff r (move w) : ℝ) +
            δ * replayValue G move σ δ k (finiteChild G w r (move w))) := by
    unfold replayValue
    rw [componentFinite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsum : (∑ b : Fin n, ((ofPureOpponent move).moveMass w b).toReal *
        ((G.payoff r b : ℝ) + δ * componentFinite G (ofPureOpponent move) σ δ k
          (finiteChild G w r b))) =
        (G.payoff r (move w) : ℝ) +
          δ * componentFinite G (ofPureOpponent move) σ δ k (finiteChild G w r (move w)) := by
      rw [Finset.sum_eq_single (move w)]
      · simp [ofPureOpponent]
      · intro b _ hne; simp [ofPureOpponent, hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hsum]
    ring
  have hrho_step (k : ℕ) (w : History (Fin m) (Fin n)) :
      replayValue G move ρ δ (k + 1) w =
        (1 - δ) * (G.payoff (bestAct w.encode) (move w) : ℝ) +
          δ * replayValue G move ρ δ k (finiteChild G w (bestAct w.encode) (move w)) := by
    rw [hreplay_step ρ]
    rw [Finset.sum_eq_single (bestAct w.encode)]
    · simp [ρ]
    · intro r _ hne; simp [ρ, PMF.pure_apply, hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hpsum (w : History (Fin m) (Fin n)) : (∑ r : Fin m, (π w r).toReal) = 1 :=
    finite_policy_toReal_sum π w
  have hunaligned_hi : ∀ k (w : History (Fin m) (Fin n)), u <+: w → w.length + k ≤ (j + 1) ^ 2 →
      aligned bestAct u.length w.encode = false →
      replayValue G move π δ k w ≤ (1 - δ ^ k) * (v + a) := by
    intro k
    induction k with
    | zero => intro _ _ _ _; simp [replayValue, componentFinite]
    | succ k ih =>
      intro w hp hlen hal
      have hhi : w.length < (j + 1) ^ 2 := by omega
      have hmw := hmove_unaligned w hp hhi hal
      rw [hreplay_step, hmw]
      have hchild_hi (r : Fin m) :
          replayValue G move π δ k (finiteChild G w r (base w.encode)) ≤
            (1 - δ ^ k) * (v + a) := by
        refine ih _ (hp.trans (List.prefix_append _ _))
          (by simp [finiteChild]; omega) ?_
        rw [haligned_step w r (base w.encode) hp.length_le, hal, Bool.false_and]
      calc
        _ ≤ ∑ r : Fin m, (π w r).toReal *
            ((1 - δ) * (G.payoff r (base w.encode) : ℝ) + δ * ((1 - δ ^ k) * (v + a))) := by
          refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hchild_hi r) hδ0)
        _ = (1 - δ) * stageReward G π w (base w.encode) +
            (∑ r : Fin m, (π w r).toReal) * (δ * ((1 - δ ^ k) * (v + a))) := by
          unfold stageReward
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ (1 - δ) * (v + a) + 1 * (δ * ((1 - δ ^ k) * (v + a))) := by
          rw [hpsum w]
          exact add_le_add (mul_le_mul_of_nonneg_left (hbase w) h1d.le) le_rfl
        _ = (1 - δ ^ (k + 1)) * (v + a) := by rw [pow_succ]; ring
  have hrho_lo : ∀ k (w : History (Fin m) (Fin n)), u <+: w → w.length + k ≤ (j + 1) ^ 2 →
      aligned bestAct u.length w.encode = true →
      (1 - δ ^ k) * (v + γ) ≤ replayValue G move ρ δ k w := by
    intro k
    induction k with
    | zero => intro _ _ _ _; simp [replayValue, componentFinite]
    | succ k ih =>
      intro w hp hlen hal
      have hhi : w.length < (j + 1) ^ 2 := by omega
      have hmw := hmove_aligned w hp hhi hal
      rw [hrho_step, hmw]
      have hchild_lo : (1 - δ ^ k) * (v + γ) ≤
          replayValue G move ρ δ k (finiteChild G w (bestAct w.encode) (bestOpp w.encode)) := by
        refine ih _ (hp.trans (List.prefix_append _ _)) (by simp [finiteChild]; omega) ?_
        rw [haligned_step w (bestAct w.encode) (bestOpp w.encode) hp.length_le, hal]
        simp
      have h1 := mul_le_mul_of_nonneg_left (hrew w) h1d.le
      have h2 := mul_le_mul_of_nonneg_left hchild_lo hδ0
      have hident : (1 - δ ^ (k + 1)) * (v + γ) =
          (1 - δ) * (v + γ) + δ * ((1 - δ ^ k) * (v + γ)) := by rw [pow_succ]; ring
      linarith
  have hstep_diff (k : ℕ) (w : History (Fin m) (Fin n)) (hp : u <+: w)
      (hlen : w.length + (k + 1) ≤ (j + 1) ^ 2) (hal : aligned bestAct u.length w.encode = true) :
      (π w (bestAct w.encode)).toReal * δ *
          (replayValue G move ρ δ k (finiteChild G w (bestAct w.encode) (bestOpp w.encode)) -
            replayValue G move π δ k (finiteChild G w (bestAct w.encode) (bestOpp w.encode))) +
        (1 - (π w (bestAct w.encode)).toReal) * δ * (1 - δ ^ k) * (γ - a) - (1 - δ) * θ ≤
        replayValue G move ρ δ (k + 1) w - replayValue G move π δ (k + 1) w := by
    have hhi : w.length < (j + 1) ^ 2 := by omega
    have hmw := hmove_aligned w hp hhi hal
    rw [hrho_step, hreplay_step π, hmw]
    let aStar := bestAct w.encode
    let bStar := bestOpp w.encode
    let R := (1 - δ) * (G.payoff aStar bStar : ℝ) +
      δ * replayValue G move ρ δ k (finiteChild G w aStar bStar)
    have hRsum : R = ∑ r : Fin m, (π w r).toReal * R := by
      rw [← Finset.sum_mul, hpsum w, one_mul]
    change R - _ ≥ _
    rw [hRsum, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ aStar)]
    have hterm_star :
        (π w aStar).toReal * R -
          (π w aStar).toReal *
            ((1 - δ) * (G.payoff aStar bStar : ℝ) +
              δ * replayValue G move π δ k (finiteChild G w aStar bStar)) =
        (π w aStar).toReal * δ *
          (replayValue G move ρ δ k (finiteChild G w aStar bStar) -
            replayValue G move π δ k (finiteChild G w aStar bStar)) := by
      dsimp [R]; ring
    have hrho_c : (1 - δ ^ k) * (v + γ) ≤
        replayValue G move ρ δ k (finiteChild G w aStar bStar) := by
      refine hrho_lo k _ (hp.trans (List.prefix_append _ _)) (by simp [finiteChild]; omega) ?_
      rw [haligned_step w aStar bStar hp.length_le, hal]
      simp [aStar]
    have hrest_sum : (∑ r ∈ Finset.univ.erase aStar, (π w r).toReal) = 1 - (π w aStar).toReal := by
      have := hpsum w
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ aStar)] at this
      linarith
    have hother_cont (r : Fin m) (hr : r ∈ Finset.univ.erase aStar) :
        (1 - δ ^ k) * (γ - a) ≤
          replayValue G move ρ δ k (finiteChild G w aStar bStar) -
            replayValue G move π δ k (finiteChild G w r bStar) := by
      have hne : r ≠ aStar := (Finset.mem_erase.mp hr).1
      have hpi_c : replayValue G move π δ k (finiteChild G w r bStar) ≤
          (1 - δ ^ k) * (v + a) := by
        refine hunaligned_hi k _ (hp.trans (List.prefix_append _ _))
          (by simp [finiteChild]; omega) ?_
        rw [haligned_step w r bStar hp.length_le, hal]
        simp [aStar, hne]
      linarith
    have hstage_err :
        -(1 - δ) * θ ≤
          ∑ r ∈ Finset.univ.erase aStar, (π w r).toReal *
            ((1 - δ) * ((G.payoff aStar bStar : ℝ) - (G.payoff r bStar : ℝ))) := by
      have hterm_ge (r : Fin m) :
          (if r ∈ cert w then (0 : ℝ) else -(1 - δ) * (π w r).toReal) ≤
            (π w r).toReal * ((1 - δ) * ((G.payoff aStar bStar : ℝ) - (G.payoff r bStar : ℝ))) := by
        split_ifs with hrc
        · exact mul_nonneg ENNReal.toReal_nonneg
            (mul_nonneg h1d.le (sub_nonneg.mpr (hcert w r hrc)))
        · have h0 : 0 ≤ (G.payoff aStar bStar : ℝ) := by exact_mod_cast G.payoff_nonneg aStar bStar
          have h1 : (G.payoff r bStar : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one r bStar
          have hdiff : (-1 : ℝ) ≤ (G.payoff aStar bStar : ℝ) - (G.payoff r bStar : ℝ) := by linarith
          have hmul : -(1 - δ) ≤
              (1 - δ) * ((G.payoff aStar bStar : ℝ) - (G.payoff r bStar : ℝ)) := by
            nlinarith
          have hpr : 0 ≤ (π w r).toReal := ENNReal.toReal_nonneg
          nlinarith
      have hsub_sum :
          ∑ r ∈ Finset.univ.erase aStar,
            (if r ∈ cert w then (0 : ℝ) else -(1 - δ) * (π w r).toReal) =
          -(1 - δ) * ∑ r ∈ (Finset.univ.erase aStar) \ cert w, (π w r).toReal := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase aStar) (· ∈ cert w)]
        have h1 : ∑ r ∈ (Finset.univ.erase aStar).filter (· ∈ cert w),
            (if r ∈ cert w then (0 : ℝ) else -(1 - δ) * (π w r).toReal) = 0 :=
          Finset.sum_eq_zero fun r hr => by simp [(Finset.mem_filter.mp hr).2]
        rw [h1, zero_add]
        have hfilt : (Finset.univ.erase aStar).filter (fun r => ¬ r ∈ cert w) =
            (Finset.univ.erase aStar) \ cert w := by ext r; simp
        rw [hfilt]
        refine Finset.sum_congr rfl fun r hr => ?_
        simp [(Finset.mem_sdiff.mp hr).2]
      have hmiss_le : ∑ r ∈ (Finset.univ.erase aStar) \ cert w, (π w r).toReal ≤ θ := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ENNReal.toReal_nonneg).trans
          (hmiss w)
        intro r hr
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hr ⊢
        exact hr.2
      calc
        -(1 - δ) * θ ≤ -(1 - δ) * ∑ r ∈ (Finset.univ.erase aStar) \ cert w, (π w r).toReal := by
          nlinarith
        _ = ∑ r ∈ Finset.univ.erase aStar,
              (if r ∈ cert w then (0 : ℝ) else -(1 - δ) * (π w r).toReal) := hsub_sum.symm
        _ ≤ _ := Finset.sum_le_sum fun r _ => hterm_ge r
    have hrest_lo :
        (1 - (π w aStar).toReal) * δ * (1 - δ ^ k) * (γ - a) - (1 - δ) * θ ≤
          ∑ r ∈ Finset.univ.erase aStar,
            ((π w r).toReal * R -
              (π w r).toReal *
                ((1 - δ) * (G.payoff r bStar : ℝ) +
                  δ * replayValue G move π δ k (finiteChild G w r bStar))) := by
      have hsplit :
          (∑ r ∈ Finset.univ.erase aStar,
            ((π w r).toReal * R -
              (π w r).toReal *
                ((1 - δ) * (G.payoff r bStar : ℝ) +
                  δ * replayValue G move π δ k (finiteChild G w r bStar)))) =
          (∑ r ∈ Finset.univ.erase aStar, (π w r).toReal *
            ((1 - δ) * ((G.payoff aStar bStar : ℝ) - (G.payoff r bStar : ℝ)))) +
          (∑ r ∈ Finset.univ.erase aStar, (π w r).toReal *
            (δ * (replayValue G move ρ δ k (finiteChild G w aStar bStar) -
              replayValue G move π δ k (finiteChild G w r bStar)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by dsimp [R]; ring
      rw [hsplit]
      have hcont_sum :
          (1 - (π w aStar).toReal) * δ * (1 - δ ^ k) * (γ - a) ≤
            ∑ r ∈ Finset.univ.erase aStar, (π w r).toReal *
              (δ * (replayValue G move ρ δ k (finiteChild G w aStar bStar) -
                replayValue G move π δ k (finiteChild G w r bStar))) := by
        calc
          (1 - (π w aStar).toReal) * δ * (1 - δ ^ k) * (γ - a)
              = (∑ r ∈ Finset.univ.erase aStar, (π w r).toReal) *
                  (δ * ((1 - δ ^ k) * (γ - a))) := by rw [hrest_sum]; ring
          _ = ∑ r ∈ Finset.univ.erase aStar,
                (π w r).toReal * (δ * ((1 - δ ^ k) * (γ - a))) := Finset.sum_mul _ _ _
          _ ≤ _ := Finset.sum_le_sum fun r hr =>
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hother_cont r hr) hδ0)
                ENNReal.toReal_nonneg
      linarith
    linarith
  have halign_diff : ∀ k (w : History (Fin m) (Fin n)), u <+: w → w.length + k ≤ (j + 1) ^ 2 →
      aligned bestAct u.length w.encode = true →
      -(1 - δ ^ k) * θ ≤ replayValue G move ρ δ k w - replayValue G move π δ k w := by
    intro k
    induction k with
    | zero => intro _ _ _ _; simp [replayValue, componentFinite]
    | succ k ih =>
      intro w hp hlen hal
      have hstep := hstep_diff k w hp hlen hal
      have hih : -(1 - δ ^ k) * θ ≤
          replayValue G move ρ δ k (finiteChild G w (bestAct w.encode) (bestOpp w.encode)) -
            replayValue G move π δ k (finiteChild G w (bestAct w.encode) (bestOpp w.encode)) := by
        refine ih _ (hp.trans (List.prefix_append _ _)) (by simp [finiteChild]; omega) ?_
        rw [haligned_step w (bestAct w.encode) (bestOpp w.encode) hp.length_le, hal]
        simp
      have hp1 : (π w (bestAct w.encode)).toReal ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (π w) _)).trans_eq
          ENNReal.toReal_one
      have hpow_le : δ ^ k ≤ 1 := pow_le_one₀ hδ0 hδ1.le
      have hnonneg2 : 0 ≤ (1 - (π w (bestAct w.encode)).toReal) * δ * (1 - δ ^ k) * (γ - a) := by
        have hga : 0 ≤ γ - a := by linarith
        have h1p : 0 ≤ 1 - (π w (bestAct w.encode)).toReal := sub_nonneg.mpr hp1
        have h1dk : 0 ≤ 1 - δ ^ k := sub_nonneg.mpr hpow_le
        positivity
      have hθ0 : 0 ≤ θ := by linarith
      have h1 : -(1 - δ ^ k) * θ * δ ≤
          (π w (bestAct w.encode)).toReal * δ *
            (replayValue G move ρ δ k (finiteChild G w (bestAct w.encode) (bestOpp w.encode)) -
              replayValue G move π δ k
                (finiteChild G w (bestAct w.encode) (bestOpp w.encode))) := by
        have h1a : (π w (bestAct w.encode)).toReal * δ * (-(1 - δ ^ k) * θ) ≤
            (π w (bestAct w.encode)).toReal * δ *
              (replayValue G move ρ δ k (finiteChild G w (bestAct w.encode) (bestOpp w.encode)) -
                replayValue G move π δ k (finiteChild G w (bestAct w.encode) (bestOpp w.encode))) :=
          mul_le_mul_of_nonneg_left hih (mul_nonneg ENNReal.toReal_nonneg hδ0)
        have h1b : -(1 - δ ^ k) * θ * δ ≤
            (π w (bestAct w.encode)).toReal * δ * (-(1 - δ ^ k) * θ) := by
          have : 0 ≤ (1 - (π w (bestAct w.encode)).toReal) * δ * (1 - δ ^ k) * θ := by
            have h1p : 0 ≤ 1 - (π w (bestAct w.encode)).toReal := sub_nonneg.mpr hp1
            have h1dk : 0 ≤ 1 - δ ^ k := sub_nonneg.mpr hpow_le
            positivity
          linarith
        exact h1b.trans h1a
      have hident : -(1 - δ ^ (k + 1)) * θ = -(1 - δ ^ k) * θ * δ - (1 - δ) * θ := by
        rw [pow_succ]; ring
      linarith
  have hDge : j + 1 ≤ D := by
    dsimp [D]
    have hsq : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
    omega
  have hDpos : 1 ≤ D := by omega
  have hDsplit : D = (D - 1) + 1 := by omega
  rw [hDsplit]
  have hstepu := hstep_diff (D - 1) u List.prefix_rfl (by dsimp [D]; omega) haligned_u
  have hchild_diff : -(1 - δ ^ (D - 1)) * θ ≤
      replayValue G move ρ δ (D - 1) (finiteChild G u (bestAct u.encode) (bestOpp u.encode)) -
        replayValue G move π δ (D - 1) (finiteChild G u (bestAct u.encode) (bestOpp u.encode)) := by
    refine halign_diff (D - 1) _ (List.prefix_append _ _)
      (by simp [finiteChild]; dsimp [D]; omega) ?_
    rw [haligned_step u (bestAct u.encode) (bestOpp u.encode) le_rfl, haligned_u]
    simp
  have hpowD : δ ^ (D - 1) < a :=
    (pow_le_pow_of_le_one hδ0 hδ1.le (by omega : j ≤ D - 1)).trans_lt htail
  have hQhalf : (1 / 2 : ℝ) < 1 - δ ^ (D - 1) := by linarith
  have hga : γ / 2 ≤ γ - a := by linarith
  have hτpos : 0 < τ := by
    by_contra h
    push Not at h
    have : d * τ * γ / 128 ≤ 0 := by nlinarith [mul_pos hd hγ]
    linarith
  have hpos_term : 24 * a ≤
      (1 - (π u (bestAct u.encode)).toReal) * δ * (1 - δ ^ (D - 1)) * (γ - a) := by
    have h1 : 3 / 4 * τ ≤ 1 - (π u (bestAct u.encode)).toReal := by linarith
    have h12 : (3 / 4 * τ) * d ≤ (1 - (π u (bestAct u.encode)).toReal) * δ :=
      mul_le_mul h1 hδ hd.le (by linarith)
    have h12_nonneg : 0 ≤ (1 - (π u (bestAct u.encode)).toReal) * δ :=
      mul_nonneg (by linarith) hδ0
    have h123 : (3 / 4 * τ) * d * (1 / 2) ≤
        (1 - (π u (bestAct u.encode)).toReal) * δ * (1 - δ ^ (D - 1)) :=
      mul_le_mul h12 hQhalf.le (by norm_num) h12_nonneg
    have h123_nonneg : 0 ≤ (1 - (π u (bestAct u.encode)).toReal) * δ * (1 - δ ^ (D - 1)) :=
      mul_nonneg h12_nonneg (by linarith)
    have h2 : (3 / 4 * τ) * d * (1 / 2) * (γ / 2) ≤
        (1 - (π u (bestAct u.encode)).toReal) * δ * (1 - δ ^ (D - 1)) * (γ - a) :=
      mul_le_mul h123 hga (by linarith) h123_nonneg
    linarith
  have hp1 : (π u (bestAct u.encode)).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (π u) _)).trans_eq ENNReal.toReal_one
  have hQle : 1 - δ ^ (D - 1) ≤ 1 := by linarith [pow_nonneg hδ0 (D - 1)]
  have hneg_term : -(1 - δ ^ (D - 1)) * θ * δ ≤
      (π u (bestAct u.encode)).toReal * δ *
        (replayValue G move ρ δ (D - 1) (finiteChild G u (bestAct u.encode) (bestOpp u.encode)) -
          replayValue G move π δ (D - 1)
            (finiteChild G u (bestAct u.encode) (bestOpp u.encode))) := by
    have h1a : (π u (bestAct u.encode)).toReal * δ * (-(1 - δ ^ (D - 1)) * θ) ≤
        (π u (bestAct u.encode)).toReal * δ *
          (replayValue G move ρ δ (D - 1) (finiteChild G u (bestAct u.encode) (bestOpp u.encode)) -
            replayValue G move π δ (D - 1)
              (finiteChild G u (bestAct u.encode) (bestOpp u.encode))) :=
      mul_le_mul_of_nonneg_left hchild_diff (mul_nonneg ENNReal.toReal_nonneg hδ0)
    have h1b : -(1 - δ ^ (D - 1)) * θ * δ ≤
        (π u (bestAct u.encode)).toReal * δ * (-(1 - δ ^ (D - 1)) * θ) := by
      have : 0 ≤ (1 - (π u (bestAct u.encode)).toReal) * δ * (1 - δ ^ (D - 1)) * θ := by
        have h1p : 0 ≤ 1 - (π u (bestAct u.encode)).toReal := sub_nonneg.mpr hp1
        have h1dk : 0 ≤ 1 - δ ^ (D - 1) := by linarith
        have hθ0 : 0 ≤ θ := by linarith
        positivity
      linarith
    exact h1b.trans h1a
  have hθ_bound : -(4 * a) ≤ -(1 - δ ^ (D - 1)) * θ * δ - (1 - δ) * θ := by
    have hident : -(1 - δ ^ ((D - 1) + 1)) * θ = -(1 - δ ^ (D - 1)) * θ * δ - (1 - δ) * θ := by
      rw [pow_succ]; ring
    rw [← hident, hθ]
    have : 0 ≤ δ ^ ((D - 1) + 1) := pow_nonneg hδ0 _
    nlinarith
  linarith

theorem detected_mixture_loss {m n : ℕ} [NeZero m] [NeZero n]
    (G : RewardableZeroCounterGame m n) {Index : Type*} (P : FiniteSemimeasurePrior m n Index)
    (π : Policy (Fin m) (Fin n)) (select : Enc m n → Fin m) (base : Enc m n → Fin n)
    (detect : Enc m n → Bool) (bestAct : Enc m n → Fin m) (bestOpp : Enc m n → Fin n)
    (cert : History (Fin m) (Fin n) → Finset (Fin m))
    (h : History (Fin m) (Fin n)) (j : ℕ) (c v γ τ a θ δ d : ℝ)
    (hd : 0 < d) (hδ : d ≤ δ) (hδ1 : δ < 1) (ha : 0 < a) (ha1 : a ≤ 1 / 16)
    (hγ : 0 < γ) (hγa : a ≤ γ / 2) (hθ : θ = 4 * a) (hprod : d * τ * γ / 128 = a) (hv0 : 0 ≤ v)
    (hbase : ∀ w, stageReward G π w (base w.encode) ≤ v + a)
    (hdetSpec : ∀ w, detect w.encode = true → ∀ r : Fin m, (π w r).toReal ≤ 1 - 3 / 4 * τ)
    (hbestPos : ∀ w, 0 < π w (bestAct w.encode))
    (hrew : ∀ w : History (Fin m) (Fin n),
      v + γ ≤ (G.payoff (bestAct w.encode) (bestOpp w.encode) : ℝ))
    (hcert : ∀ w, ∀ r ∈ cert w,
      (G.payoff r (bestOpp w.encode) : ℝ) ≤ (G.payoff (bestAct w.encode) (bestOpp w.encode) : ℝ))
    (hmiss : ∀ w, (∑ r ∈ Finset.univ \ cert w, (π w r).toReal) ≤ θ) :
    let move := fun w : History (Fin m) (Fin n) =>
      blockReplay G select base detect bestAct bestOpp w.encode
    let hSafe := finiteChild G h (select h.encode) (move h)
    0 < c →
    (∀ w, MarkerTree G π select move w → c ≤ evidenceReal G P w) →
    h.length = j ^ 2 → 1 - a < c / evidenceReal G P h → δ ^ j < a →
    (∃ u, MarkerTree G π select move u ∧ hSafe <+: u ∧ u.length ≤ j ^ 2 + j ∧
      detect u.encode = true) →
    ∃ u : History (Fin m) (Fin n), MarkerTree G π select move u ∧
      G.normalizedValue P π δ u + a <
        G.normalizedValue P (fun w => PMF.pure (bestAct w.encode)) δ u := by
  classical
  intro move hSafe hc hf hlen hratio htail hdetected
  let S : Set (History (Fin m) (Fin n)) := {w | MarkerTree G π select move w}
  let ρ : Policy (Fin m) (Fin n) := fun w => PMF.pure (bestAct w.encode)
  have hwitness : ∃ k : ℕ, ∃ w ∈ S, hSafe <+: w ∧ w.length = k ∧
      k ≤ j ^ 2 + j ∧ detect w.encode = true := by
    obtain ⟨w, hw, hp, hhi, hdet⟩ := hdetected
    exact ⟨w.length, w, hw, hp, rfl, hhi, hdet⟩
  obtain ⟨u, hu, hsu, hul, huHi, hud⟩ := Nat.find_spec hwitness
  have hSafeLen : hSafe.length = j ^ 2 + 1 := by simp [hSafe, finiteChild, hlen]
  have huLo : j ^ 2 < u.length := by
    have := hsu.length_le
    omega
  have huBound : u.length ≤ j ^ 2 + j := by omega
  have hfirst : ∀ i, j ^ 2 < i → i < u.length →
      detect (History.encode (u.take i)) = false := by
    intro i hi hiu
    cases hdet : detect (History.encode (u.take i)) with
    | false => rfl
    | true =>
      exfalso
      have htree := (marker_tree_prefix_evidence G P π select move hu (List.take_prefix i u)).1
      have hprefix : hSafe <+: u.take i := List.prefix_take_iff.mpr ⟨hsu, by omega⟩
      have hlt : i < Nat.find hwitness := by omega
      exact (Nat.find_min hwitness hlt)
        ⟨u.take i, htree, hprefix, by simp [List.length_take, hiu.le], by omega, hdet⟩
  let D := (j + 1) ^ 2 - u.length
  have hblock : u.length + j + 1 ≤ (j + 1) ^ 2 := by nlinarith
  have hD : u.length + D = (j + 1) ^ 2 := by dsimp [D]; omega
  have hjD : j ≤ D := by omega
  have hδ0 : 0 ≤ δ := hd.le.trans hδ
  have htailD : δ ^ D < a :=
    (pow_le_pow_of_le_one hδ0 hδ1.le hjD).trans_lt htail
  have hwindow (σ : Policy (Fin m) (Fin n))
      (hsupp : ∀ w r, 0 < σ w r → 0 < π w r) : prefixWindow G move σ S u D := by
    intro w hw huw hwlen r hr
    refine MarkerTree.next hw (hsupp w r hr) (fun hm => ?_)
    have hlo := huw.length_le
    have hhi : w.length < (j + 1) ^ 2 := by rwa [hD] at hwlen
    have hsqrt : Nat.sqrt w.length = j :=
      (Nat.eq_sqrt'.2 ⟨by omega, hhi⟩).symm
    rw [Games.FullLengthPrior.marker, hsqrt] at hm
    omega
  have hπ := hwindow π (fun _ _ hp => hp)
  have hρ := hwindow ρ (fun w r hr => by
    by_cases heq : r = bestAct w.encode
    · simpa only [heq] using hbestPos w
    · simp [ρ, PMF.pure_apply_of_ne _ _ heq] at hr)
  have hgain : 12 * a ≤ replayValue G move ρ δ D u - replayValue G move π δ D u :=
    detected_replay_gain G π select base detect bestAct bestOpp cert u j v γ τ a θ δ d
      hd hδ hδ1 ha hγ hγa hθ hprod hv0 hbase hrew hcert hmiss
      (hdetSpec u hud _) huLo huBound htail (by linarith)
      (detected_block_rules G detect u j ⟨huLo, huBound⟩ hud hfirst)
  let β := c / evidenceReal G P u
  have heu := hc.trans_le (hf u hu)
  have hhPrefix : h <+: u := (List.prefix_append h _).trans hsu
  have hem := marker_tree_prefix_evidence G P π select move hu hhPrefix
  have hβ : 1 - a < β :=
    hratio.trans_le (div_le_div_of_nonneg_left hc.le heu hem.2)
  have hβle : β ≤ 1 := (div_le_one heu).2 (hf u hu)
  have hβhalf : 1 / 2 ≤ β := by linarith
  have hscaled : 6 * a ≤ β * (replayValue G move ρ δ D u - replayValue G move π δ D u) := by
    calc
      6 * a = (1 / 2 : ℝ) * (12 * a) := by ring
      _ ≤ β * (12 * a) := mul_le_mul_of_nonneg_right hβhalf (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hgain (by linarith)
  have herr : (1 - β) * (1 - δ ^ D) ≤ 1 - β :=
    mul_le_of_le_one_right (sub_nonneg.mpr hβle) (by linarith [pow_nonneg hδ0 D])
  have lower : β * replayValue G move ρ δ D u ≤ G.normalizedValue P ρ δ u :=
    (finite_replay_transfer G P move ρ S c δ hc hδ0 hδ1 hf u hu D hρ).1.trans
      (finite_to_infinite_window G P ρ δ hδ0 hδ1 D u).1
  have upper : G.normalizedValue P π δ u ≤ β * replayValue G move π δ D u +
      (1 - β) * (1 - δ ^ D) + δ ^ D :=
    (finite_to_infinite_window G P π δ hδ0 hδ1 D u).2.trans
      (add_le_add_left (finite_replay_transfer G P move π S c δ hc hδ0 hδ1 hf u hu D hπ).2 _)
  refine ⟨u, hu, ?_⟩
  change G.normalizedValue P π δ u + a < G.normalizedValue P ρ δ u
  rw [mul_sub] at hscaled
  linarith

theorem finite_game_floors {m n : ℕ} [NeZero m] [NeZero n]
    (G : RewardableZeroCounterGame m n) :
    ∃ μ v γ : ℝ,
      0 < μ ∧ μ ≤ 1 ∧ (∀ s : Fin m, ∃ r : Fin m, μ ≤ (G.payoff r (G.counterMove s) : ℝ)) ∧
      0 ≤ v ∧ (∀ p : PMF (Fin m), ∃ b : Fin n,
        (∑ r : Fin m, (p r).toReal * (G.payoff r b : ℝ)) ≤ v) ∧
      0 < γ ∧ γ ≤ 1 ∧ (∀ r : Fin m, ∃ b : Fin n, v + γ ≤ (G.payoff r b : ℝ)) := by
  obtain ⟨response, hresponse⟩ := Classical.skolem.mp G.counter_best_pos
  let reward (s : Fin m) : ℝ := G.payoff (response s) (G.counterMove s)
  obtain ⟨sMin, _, hMin⟩ :=
    Finset.exists_min_image Finset.univ reward Finset.univ_nonempty
  have hv : 0 ≤ G.stageCap := by
    obtain ⟨b, hb⟩ := G.stageCap_bound (PMF.pure (0 : Fin m))
    exact (Finset.sum_nonneg fun r _ =>
      mul_nonneg ENNReal.toReal_nonneg (by exact_mod_cast G.payoff_nonneg r b)).trans hb
  have hγ : G.rewardGap ≤ 1 := by
    obtain ⟨b, hb⟩ := G.row_rewardable (0 : Fin m)
    have hpayoff : (G.payoff 0 b : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one 0 b
    exact (le_add_of_nonneg_left hv).trans (hb.trans hpayoff)
  refine ⟨reward sMin, G.stageCap, G.rewardGap, ?_, ?_, ?_, hv, G.stageCap_bound,
    G.rewardGap_pos, hγ, G.row_rewardable⟩
  · dsimp [reward]
    exact_mod_cast hresponse sMin
  · dsimp [reward]
    exact_mod_cast G.payoff_le_one (response sMin) (G.counterMove sMin)
  · intro s
    exact ⟨response s, hMin s (Finset.mem_univ s)⟩

theorem utm_finite_dichotomy {m n : ℕ} [NeZero m] [NeZero n] (U : FinitePrefixFreeUTM m n)
    (kraft : PrefixFreeKraft U.dom) (q : List Bool)
    (hq : ∀ p ∈ U.dom, q ++ p ∈ U.dom ∧
      ∀ u : Enc m n, U.eval (q ++ p) u = U.eval p (finiteMarkerCut u))
    (G : RewardableZeroCounterGame m n) (μ v γ a : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : ∀ s : Fin m, ∃ r : Fin m, μ ≤ (G.payoff r (G.counterMove s) : ℝ))
    (hv0 : 0 ≤ v)
    (hv : ∀ p : PMF (Fin m), ∃ b : Fin n, (∑ r : Fin m, (p r).toReal * (G.payoff r b : ℝ)) ≤ v)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hγ : ∀ r : Fin m, ∃ b : Fin n, v + γ ≤ (G.payoff r b : ℝ))
    (ha : a = (μ / 8) * (((2 : ℝ) ^ q.length)⁻¹ * μ / 16) * γ / 128)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (π : Policy (Fin m) (Fin n)) (hπ : π.Computable) :
    ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
      ρ.Computable ∧
      0 < π.historyMass h ∧ 0 < G.evidence (utmPrior U kraft) h ∧
      G.normalizedValue (utmPrior U kraft) π δ h +
        min a ((1 / (2 * (m : ℝ))) * (((2 : ℝ) ^ q.length)⁻¹ * μ / 16)) / 2 <
        G.normalizedValue (utmPrior U kraft) ρ δ h := by
  classical
  let P := utmPrior U kraft
  let lam : ℝ := ((2 : ℝ) ^ q.length)⁻¹
  let d : ℝ := μ / 8
  let τ : ℝ := lam * μ / 16
  let p₀ : ℝ := 1 / (2 * (m : ℝ))
  let ε : ℝ := min a (p₀ * τ) / 2
  change ∃ h ρ, ρ.Computable ∧ 0 < π.historyMass h ∧ 0 < G.evidence P h ∧
    G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hlam : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hd : 0 < d := by positivity
  have hd8 : d ≤ 1 / 8 := by dsimp [d]; linarith
  have hτ : 0 < τ := by positivity
  have hτμ : τ ≤ μ / 16 := by
    exact div_le_div_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_right hlam1 hμ0.le) (by norm_num)
  have hτ16 : τ ≤ 1 / 16 := by linarith
  have hprod : d * τ * γ / 128 = a := ha.symm
  have ha0 : 0 < a := by rw [← hprod]; positivity
  have haτ : a ≤ τ / 1024 := by
    rw [← hprod]
    have h₁ := mul_le_mul_of_nonneg_right hd8 hτ.le
    have h₂ := mul_le_mul_of_nonneg_left hγ1 (show 0 ≤ d * τ by positivity)
    linarith
  have haμ : a ≤ μ / 16384 := by linarith
  have ha16 : a ≤ 1 / 16 := by linarith
  have haγ : a ≤ γ / 2 := by
    rw [← hprod]
    have hdt : d * τ ≤ 1 :=
      calc
        d * τ ≤ (1 / 8) * (1 / 16) := mul_le_mul hd8 hτ16 hτ.le (by norm_num)
        _ ≤ 1 := by norm_num
    have h := mul_le_mul_of_nonneg_right hdt hγ0.le
    linarith
  have hgrid : a / (2 * (m : ℝ)) ≤ τ / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mpr
    have h := mul_le_mul_of_nonneg_left hm hτ.le
    linarith
  have hp₀ : 0 < p₀ := by positivity
  have hεa : ε ≤ a := by
    have h := min_le_left a (p₀ * τ)
    dsimp [ε]
    linarith
  have hεp : ε < p₀ * τ := by
    have h := min_le_right a (p₀ * τ)
    have hpos : 0 < p₀ * τ := mul_pos hp₀ hτ
    dsimp [ε]
    linarith
  obtain ⟨select, hselect, hmass⟩ := hπ.exists_pure_selector
  have hfloor (h : History (Fin m) (Fin n)) : p₀ ≤ (π h (select h.encode)).toReal := by
    simpa [p₀] using hmass h
  have hselectPos (h : History (Fin m) (Fin n)) : 0 < π h (select h.encode) := by
    exact (ENNReal.toReal_pos_iff.mp (hp₀.trans_le (hfloor h))).1
  obtain ⟨detect, base, bestAct, bestOpp, cert, hdetect, hbaseComp, hact, hopp,
      hdet, hbaseLow, hbase, hbestPos, hrew, hcert, hmiss⟩ :=
    exists_computable_stage_tools G π hπ v γ τ a (4 * a) hv hγ hτ ha0 hgrid rfl ha16
  let moveSelect := blockReplay G select base detect bestAct bestOpp
  let move := fun w : History (Fin m) (Fin n) => moveSelect w.encode
  have hmoveComp : _root_.Computable moveSelect :=
    block_replay_computable G select base detect bestAct bestOpp hselect hbaseComp hdetect hact hopp
  have hmoveAt (w : History (Fin m) (Fin n)) (hw : Games.FullLengthPrior.marker w.length) :
      move w = G.counterMove (select w.encode) := by
    apply block_replay_at_marker
    simpa [History.encode] using hw
  obtain ⟨c, hc, hcTree, hnear⟩ :=
    marker_tree_evidence_floor U kraft G π select moveSelect hmoveComp hmoveAt
  have reachable (w : History (Fin m) (Fin n)) (hw : MarkerTree G π select move w) :
      0 < π.historyMass w ∧ 0 < G.evidence P w := by
    refine ⟨(marker_tree_invariants G π select move hmoveAt w hw).1, ?_⟩
    have he := hc.trans_le (hcTree w hw)
    change 0 < (G.evidence P w).toReal at he
    exact (ENNReal.toReal_pos_iff.mp he).1
  obtain ⟨h, j, hh, hj, hlen, hratio, htail⟩ :=
    tree_late_marker G P π select move c a δ hc ha0 hδ hδ1
      (fun w _ => hselectPos w) hcTree (hnear a ha0)
  have hmarker : Games.FullLengthPrior.marker h.length := by
    simp [Games.FullLengthPrior.marker, hlen, Nat.sqrt_eq']
  let s := select h.encode
  let safe := finiteChild G h s (move h)
  have hmove : move h = G.counterMove s := hmoveAt h hmarker
  have hsafe : MarkerTree G π select move safe :=
    MarkerTree.next hh (hselectPos h) (fun _ => rfl)
  have he : 0 < evidenceReal G P h := hc.trans_le (hcTree h hh)
  obtain ⟨rStar, hrStar⟩ := hμ s
  let C : Policy (Fin m) (Fin n) := fun _ => PMF.pure rStar
  let F (r : Fin m) := G.normalizedValue P (ChronologicalPrior.forceAction π h r) δ h
  let W := G.normalizedValue P π δ h
  have liftMarker (hgap : τ ≤ G.normalizedValue P C δ h - F s) :
      ∃ ρ : Policy (Fin m) (Fin n), ρ.Computable ∧ W + ε < G.normalizedValue P ρ δ h := by
    by_contra! hnone
    have hC : C.Computable :=
      Policy.computable_pure (fun _ : Enc m n => rStar) (_root_.Computable.const rStar)
    have hF (r : Fin m) : F r ≤ W + ε :=
      hnone _ (ChronologicalPrior.forceAction_computable π hπ h r)
    have hsGap : τ ≤ W + ε - F s := by linarith [hnone C hC]
    have hweighted : p₀ * τ ≤ (π h s).toReal * (W + ε - F s) :=
      mul_le_mul (hfloor h) hsGap hτ.le ENNReal.toReal_nonneg
    have hsum : (∑ r : Fin m, (π h r).toReal * (W + ε - F r)) = ε := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        finite_policy_toReal_sum, one_mul]
      have hW : W = ∑ r : Fin m, (π h r).toReal * F r :=
        normalized_first_action G P π h δ hδ hδ1
      linarith
    have hsingle := Finset.single_le_sum
      (f := fun r : Fin m => (π h r).toReal * (W + ε - F r))
      (fun r _ => mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hF r)))
      (Finset.mem_univ s)
    exact (not_le_of_gt hεp) (hweighted.trans (hsingle.trans_eq hsum))
  have atMarker (hgap : τ ≤ G.normalizedValue P C δ h - F s) :
      ∃ w ρ, ρ.Computable ∧ 0 < π.historyMass w ∧ 0 < G.evidence P w ∧
        G.normalizedValue P π δ w + ε < G.normalizedValue P ρ δ w := by
    obtain ⟨ρ, hρ, hgain⟩ := liftMarker hgap
    exact ⟨h, ρ, hρ, (reachable h hh).1, (reachable h hh).2, hgain⟩
  by_cases hsmall : δ ≤ d
  · apply atMarker
    have hgain := small_discount_marker_gain G P π select move h c μ a δ hδ hsmall hμ0 hμ1
      ha0 haμ s rStar rfl hmove hrStar hc he (hcTree safe hsafe) hratio
    linarith
  by_cases hdetected : ∃ u, MarkerTree G π select move u ∧ safe <+: u ∧
      u.length ≤ j ^ 2 + j ∧ detect u.encode = true
  · obtain ⟨u, hu, hgain⟩ :=
      detected_mixture_loss G P π select base detect bestAct bestOpp cert h j c v γ τ a (4 * a) δ d
        hd (le_of_not_ge hsmall) hδ1 ha0 ha16 hγ0 haγ rfl hprod hv0 hbase hdet hbestPos hrew
        hcert hmiss hc hcTree hlen hratio htail hdetected
    exact ⟨u, _, Policy.computable_pure bestAct hact, (reachable u hu).1, (reachable u hu).2,
      (add_le_add_right hεa _).trans_lt hgain⟩
  · apply atMarker
    have hundetected (u : History (Fin m) (Fin n)) (hu : MarkerTree G π select move u)
        (hpref : safe <+: u) (hul : u.length ≤ j ^ 2 + j) : detect u.encode = false := by
      cases hdu : detect u.encode
      · rfl
      · exact (hdetected ⟨u, hu, hpref, hul, hdu⟩).elim
    have hupper : F s < 2 * τ + 3 * a :=
      undetected_safe_value G P π select base detect bestAct bestOpp h j c τ a δ hδ hδ1 hτ ha0
        hbaseLow hc hcTree hh hsafe hj hlen hratio htail hundetected
    have hclean := (marker_tree_invariants G π select move hmoveAt h hh).2.1
    have hlower : lam * μ * (evidenceReal G P safe / evidenceReal G P h) ≤
        G.normalizedValue P C δ h :=
      utm_wrapped_marker_value_lower U kraft q hq G h s rStar (move h) μ hμ0
        (by rwa [hmove]) hmove hclean hmarker he δ hδ hδ1
    have hsafeRatio : 1 - a < evidenceReal G P safe / evidenceReal G P h :=
      hratio.trans_le (div_le_div_of_nonneg_right (hcTree safe hsafe) he.le)
    have hratioHalf : (1 / 2 : ℝ) ≤ evidenceReal G P safe / evidenceReal G P h := by linarith
    have hgain := mul_le_mul_of_nonneg_left hratioHalf (show 0 ≤ lam * μ by positivity)
    dsimp only [τ] at hτ haτ hupper ⊢
    linarith

/-! ## Section 6: Concrete finiteCodeUTM, 3×3 RPS witness, and finite Bellman optimality -/

noncomputable def finiteCodeEval (m n : ℕ) (p : List Bool) (u : Enc m n) : Part (Fin n) :=
  match Games.UTM.parseBitsFuel p.length p with
  | some (c, []) =>
    (c.eval (Encodable.encode u)).bind fun k =>
      (Encodable.decode (α := Fin n) k : Part (Fin n))
  | _ => Part.none

theorem finiteCodeEval_codeToBits (m n : ℕ) (c : Nat.Partrec.Code) (u : Enc m n) :
    finiteCodeEval m n (Games.UTM.codeToBits c) u =
      (c.eval (Encodable.encode u)).bind fun k =>
        (Encodable.decode (α := Fin n) k : Part (Fin n)) := by
  have hparse : Games.UTM.parseBitsFuel (Games.UTM.codeToBits c).length
      (Games.UTM.codeToBits c) = some (c, []) := by
    simpa only [List.append_nil] using
      Games.UTM.parseBitsFuel_codeToBits c (Games.UTM.codeToBits c).length []
        (Games.UTM.codeDepth_le_codeToBits_length c)
  simp [finiteCodeEval, hparse]

theorem finiteCodeUTM_universal (m n : ℕ) :
    ∀ move : Enc m n → Fin n, _root_.Computable move →
      ∃ p ∈ Games.UTM.codeDom, ∀ u : Enc m n, finiteCodeEval m n p u = Part.some (move u) := by
  intro move hmove
  rcases Nat.Partrec.Code.exists_code.mp hmove with ⟨c, hc⟩
  refine ⟨Games.UTM.codeToBits c, ⟨c, rfl⟩, ?_⟩
  intro u
  rw [finiteCodeEval_codeToBits, hc]
  simp

theorem finiteCodeUTM_prefixCompile (m n : ℕ) :
    ∀ f : Enc m n → Enc m n, _root_.Computable f →
      ∃ q : List Bool, ∀ p ∈ Games.UTM.codeDom,
        q ++ p ∈ Games.UTM.codeDom ∧
          ∀ u : Enc m n, finiteCodeEval m n (q ++ p) u = finiteCodeEval m n p (f u) := by
  intro f hf
  rcases Nat.Partrec.Code.exists_code.mp hf with ⟨transform, htransform⟩
  refine ⟨[true, true, false] ++ Games.UTM.codeToBits transform, ?_⟩
  rintro _ ⟨c, rfl⟩
  change Games.UTM.codeToBits (.comp c transform) ∈ Games.UTM.codeDom ∧
    ∀ u, finiteCodeEval m n (Games.UTM.codeToBits (.comp c transform)) u =
      finiteCodeEval m n (Games.UTM.codeToBits c) (f u)
  refine ⟨⟨.comp c transform, rfl⟩, ?_⟩
  intro u
  have hencoded : transform.eval (Encodable.encode u) =
      Part.some (Encodable.encode (f u)) := by
    rw [htransform]
    simp
  rw [finiteCodeEval_codeToBits, finiteCodeEval_codeToBits]
  change ((transform.eval (Encodable.encode u)).bind fun k => c.eval k).bind _ =
    (c.eval (Encodable.encode (f u))).bind _
  rw [hencoded, Part.bind_some]

noncomputable def finiteCodeUTM (m n : ℕ) : FinitePrefixFreeUTM m n where
  dom := Games.UTM.codeDom
  prefixFree := Games.UTM.codeToBits_prefix_free
  eval := finiteCodeEval m n
  universal := finiteCodeUTM_universal m n
  prefixCompile := finiteCodeUTM_prefixCompile m n

theorem finiteCodeUTM_computable_weights (m n : ℕ)
    (kraft : PrefixFreeKraft (finiteCodeUTM m n).dom) :
    HasComputableWeights (utmPrior (finiteCodeUTM m n) kraft) := by
  exact Games.UTM.codeUTM_computable_weights kraft

theorem rpsPayoff_nonneg (a b : Fin 3) : 0 ≤ rpsPayoff a b := by
  unfold rpsPayoff
  exact ite_nonneg (by norm_num) (ite_nonneg zero_le_one le_rfl)

theorem rpsPayoff_le_one (a b : Fin 3) : rpsPayoff a b ≤ 1 := by
  unfold rpsPayoff
  split_ifs <;> norm_num

theorem rpsPayoff_counter_zero (a : Fin 3) :
    rpsPayoff a ⟨(a.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ = 0 := by
  fin_cases a <;> decide

theorem rpsPayoff_counter_best_pos (a : Fin 3) :
    ∃ r : Fin 3, 0 < rpsPayoff r ⟨(a.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by
  refine ⟨⟨(a.val + 2) % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
  fin_cases a <;> decide

theorem rpsPayoff_stageCap_bound (p : PMF (Fin 3)) :
    ∃ b : Fin 3, (∑ a : Fin 3, (p a).toReal * (rpsPayoff a b : ℝ)) ≤ 1 / 2 := by
  have hpsum : (p 0).toReal + (p 1).toReal + (p 2).toReal = 1 := by
    have h1 : (∑ a : Fin 3, (p a).toReal) = 1 :=
      finite_policy_toReal_sum (n := 3) (fun _ => p) []
    simpa [Fin.sum_univ_three, add_assoc] using h1
  by_contra h
  push Not at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [Fin.sum_univ_three, rpsPayoff] at h0 h1 h2
  linarith

theorem rpsPayoff_row_rewardable (a : Fin 3) :
    ∃ b : Fin 3, (1 / 2 : ℝ) + 1 / 2 ≤ (rpsPayoff a b : ℝ) := by
  let b : Fin 3 := ⟨(a.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
  have hpay : rpsPayoff a b = 1 := by
    dsimp [b]
    fin_cases a <;> decide
  refine ⟨b, ?_⟩
  rw [hpay]
  norm_num

noncomputable def rpsGame : RewardableZeroCounterGame 3 3 where
  payoff := rpsPayoff
  payoff_nonneg := rpsPayoff_nonneg
  payoff_le_one := rpsPayoff_le_one
  counterMove a := ⟨(a.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  counter_zero := rpsPayoff_counter_zero
  counter_best_pos := rpsPayoff_counter_best_pos
  stageCap := 1 / 2
  stageCap_bound := rpsPayoff_stageCap_bound
  rewardGap := 1 / 2
  rewardGap_pos := by norm_num
  row_rewardable := rpsPayoff_row_rewardable

theorem rps_reachable_loss (kraft : PrefixFreeKraft (finiteCodeUTM 3 3).dom) :
    let P := utmPrior (finiteCodeUTM 3 3) kraft
    ∃ h : History (Fin 3) (Fin 3),
      0 < h.length ∧ 0 < playRock.historyMass h ∧ 0 < rpsGame.evidence P h ∧
      rpsGame.normalizedValue P playRock 0 h + 1 / 4 < rpsGame.normalizedValue P playPaper 0 h := by
  intro P
  obtain ⟨p, hp, hker, hwpos⟩ :=
    utmPrior_covers (finiteCodeUTM 3 3) kraft (fun _ => (0 : Fin 3)) (Computable.const 0)
  let hRock : ℕ → History (Fin 3) (Fin 3) :=
    Nat.rec [] (fun _ prev => finiteChild rpsGame prev 0 0)
  have hRock_succ (k : ℕ) : hRock (k + 1) = finiteChild rpsGame (hRock k) 0 0 := rfl
  have hlen (k : ℕ) : (hRock k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [hRock_succ]; simp [finiteChild, ih]
  have hmass_rock (k : ℕ) : playRock.historyMass (hRock k) = 1 := by
    induction k with
    | zero => simp [hRock, Policy.historyMass]
    | succ k ih =>
      rw [hRock_succ, finiteChild, Policy.historyMass, List.reverseRecOn_concat]
      change playRock.historyMass (hRock k) * playRock (hRock k) 0 = 1
      simp [ih, playRock]
  have hkmass (k : ℕ) : rpsGame.historyMass (P.kernel p) (hRock k) = 1 := by
    induction k with
    | zero => simp [hRock, RewardableZeroCounterGame.historyMass]
    | succ k ih =>
      rw [hRock_succ, finiteChild, RewardableZeroCounterGame.historyMass, List.reverseRecOn_concat]
      change rpsGame.historyMass (P.kernel p) (hRock k) * _ = 1
      rw [ih, one_mul]
      simp only [RewardableZeroCounterGame.percept, ↓reduceIte]
      dsimp only [P]
      rw [hker]
      simp [ofPureOpponent]
  have hfloor (k : ℕ) : (P.weight p).toReal ≤ evidenceReal rpsGame P (hRock k) := by
    have hle : P.weight p ≤ rpsGame.evidence P (hRock k) := by
      unfold RewardableZeroCounterGame.evidence
      calc
        P.weight p = P.weight p * rpsGame.historyMass (P.kernel p) (hRock k) := by
          rw [hkmass k, mul_one]
        _ ≤ _ := le_tsum (fun i => P.weight i * rpsGame.historyMass (P.kernel i) (hRock k)) p
    have hne : rpsGame.evidence P (hRock k) ≠ ⊤ :=
      ((finite_evidence_le_one rpsGame P (hRock k)).trans_lt ENNReal.one_lt_top).ne
    exact ENNReal.toReal_mono hne hle
  have hcpos : 0 < (P.weight p).toReal := by
    have hne : P.weight p ≠ ⊤ := by
      have hle : P.weight p ≤ 1 := (le_tsum P.weight p).trans P.total_le_one
      exact (hle.trans_lt ENNReal.one_lt_top).ne
    exact ENNReal.toReal_pos hwpos.ne' hne
  have hexists : ∃ k : ℕ, 1 ≤ k ∧ (5 / 6 : ℝ) < rpsGame.predictReal P (hRock k) 0 := by
    by_contra hno
    push Not at hno
    have hdecay : ∀ t : ℕ, evidenceReal rpsGame P (hRock (t + 1)) ≤ (5 / 6 : ℝ) ^ t := by
      intro t
      induction t with
      | zero =>
        rw [pow_zero]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top (finite_evidence_le_one rpsGame P _)).trans_eq
          ENNReal.toReal_one
      | succ t ih =>
        have hstep := (finite_evidence_step rpsGame P (hRock (t + 1)) 0).1 0
        have hpred : rpsGame.predictReal P (hRock (t + 1)) 0 ≤ 5 / 6 := hno (t + 1) (by omega)
        have hr : hRock (t + 1 + 1) = finiteChild rpsGame (hRock (t + 1)) 0 0 := rfl
        rw [hr, ← hstep, pow_succ]
        exact mul_le_mul ih hpred ENNReal.toReal_nonneg (by positivity)
    obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one hcpos (show (5 / 6 : ℝ) < 1 by norm_num)
    linarith [hfloor (t + 1), hdecay t]
  obtain ⟨k, hk1, hpred0⟩ := hexists
  refine ⟨hRock k, by rw [hlen]; omega, by rw [hmass_rock]; norm_num, ?_, ?_⟩
  · have hposReal : 0 < evidenceReal rpsGame P (hRock k) := hcpos.trans_le (hfloor k)
    exact pos_iff_ne_zero.mpr fun hz => by simp [evidenceReal, hz] at hposReal
  · have hval0 (σ : Policy (Fin 3) (Fin 3)) :
        rpsGame.normalizedValue P σ 0 (hRock k) =
          rpsGame.finiteValue P σ 0 1 (hRock k) := by
      have hconst (N : ℕ) (hN : 1 ≤ N) :
          rpsGame.finiteValue P σ 0 N (hRock k) = rpsGame.finiteValue P σ 0 1 (hRock k) := by
        cases N with
        | zero => omega
        | succ N =>
          simp [RewardableZeroCounterGame.finiteValue]
      have hle (N : ℕ) : rpsGame.finiteValue P σ 0 N (hRock k) ≤
          rpsGame.finiteValue P σ 0 1 (hRock k) := by
        cases N with
        | zero => exact (finite_value_bounds rpsGame P σ 0 le_rfl (by norm_num)).1 1 (hRock k)
        | succ N => exact (hconst (N + 1) (by omega)).le
      have hdisc : rpsGame.discountedValue P σ 0 (hRock k) =
          rpsGame.finiteValue P σ 0 1 (hRock k) := by
        unfold RewardableZeroCounterGame.discountedValue
        exact le_antisymm (ciSup_le hle)
          (le_ciSup ⟨rpsGame.finiteValue P σ 0 1 (hRock k), by rintro _ ⟨N, rfl⟩; exact hle N⟩ 1)
      unfold RewardableZeroCounterGame.normalizedValue
      rw [hdisc]
      ring
    rw [hval0 playRock, hval0 playPaper]
    have hsum : rpsGame.predictReal P (hRock k) 0 + rpsGame.predictReal P (hRock k) 1 +
        rpsGame.predictReal P (hRock k) 2 ≤ 1 := by
      have := finite_predictReal_sum_le rpsGame P (hRock k)
      simpa [Fin.sum_univ_three, add_assoc] using this
    have hp1 : 0 ≤ rpsGame.predictReal P (hRock k) 1 := ENNReal.toReal_nonneg
    have hp2 : 0 ≤ rpsGame.predictReal P (hRock k) 2 := ENNReal.toReal_nonneg
    have hrock_v : rpsGame.finiteValue P playRock 0 1 (hRock k) =
        rpsGame.predictReal P (hRock k) 0 * (1 / 2 : ℝ) +
          rpsGame.predictReal P (hRock k) 2 := by
      simp only [RewardableZeroCounterGame.finiteValue, playRock, PMF.pure_apply,
        Fin.sum_univ_three, zero_mul, add_zero]
      have hpay0 : (rpsGame.payoff 0 0 : ℝ) = 1 / 2 := by norm_num [rpsGame, rpsPayoff]
      have hpay1 : (rpsGame.payoff 0 1 : ℝ) = 0 := by norm_num [rpsGame, rpsPayoff]
      have hpay2 : (rpsGame.payoff 0 2 : ℝ) = 1 := by norm_num [rpsGame, rpsPayoff]
      norm_num [hpay0, hpay1, hpay2]
    have hpaper_v : rpsGame.finiteValue P playPaper 0 1 (hRock k) =
        rpsGame.predictReal P (hRock k) 0 +
          rpsGame.predictReal P (hRock k) 1 * (1 / 2 : ℝ) := by
      simp only [RewardableZeroCounterGame.finiteValue, playPaper, PMF.pure_apply,
        Fin.sum_univ_three, zero_mul, add_zero]
      have hpay0 : (rpsGame.payoff 1 0 : ℝ) = 1 := by norm_num [rpsGame, rpsPayoff]
      have hpay1 : (rpsGame.payoff 1 1 : ℝ) = 1 / 2 := by norm_num [rpsGame, rpsPayoff]
      have hpay2 : (rpsGame.payoff 1 2 : ℝ) = 0 := by norm_num [rpsGame, rpsPayoff]
      norm_num [hpay0, hpay1, hpay2]
    rw [hrock_v, hpaper_v]
    linarith

noncomputable def stageActionVal {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type*}
    (P : FiniteSemimeasurePrior m n Index) (δ : ℝ) (v : History (Fin m) (Fin n) → ℝ)
    (h : History (Fin m) (Fin n)) (a : Fin m) : ℝ :=
  ∑ b : Fin n, G.predictReal P h b *
    ((G.payoff a b : ℝ) + δ * v (finiteChild G h a b))

noncomputable def optFin {m n : ℕ} [NeZero m] (G : RewardableZeroCounterGame m n)
    {Index : Type*} (P : FiniteSemimeasurePrior m n Index) (δ : ℝ) :
    ℕ → History (Fin m) (Fin n) → ℝ
  | 0, _ => 0
  | k + 1, h =>
    Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
      (fun a : Fin m => stageActionVal G P δ (optFin G P δ k) h a)

noncomputable def optVal {m n : ℕ} [NeZero m] (G : RewardableZeroCounterGame m n)
    {Index : Type*} (P : FiniteSemimeasurePrior m n Index) (δ : ℝ)
    (h : History (Fin m) (Fin n)) : ℝ :=
  ⨆ k, optFin G P δ k h

noncomputable def bellmanPolicy {m n : ℕ} [NeZero m] (G : RewardableZeroCounterGame m n)
    {Index : Type*} (P : FiniteSemimeasurePrior m n Index) (δ : ℝ) :
    Policy (Fin m) (Fin n) := by
  classical
  exact fun h => PMF.pure (Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset (Fin m))
      (fun a => stageActionVal G P δ (optVal G P δ) h a) ⟨0, Finset.mem_univ _⟩))

/-- Each action value is monotone in the continuation values under a nonnegative discount. -/
private theorem stageActionVal_mono {m n : ℕ} (G : RewardableZeroCounterGame m n)
    {Index : Type*} (P : FiniteSemimeasurePrior m n Index) (δ : ℝ) (hδ : 0 ≤ δ)
    {v w : History (Fin m) (Fin n) → ℝ} (hvw : ∀ u, v u ≤ w u)
    (h : History (Fin m) (Fin n)) (a : Fin m) :
    stageActionVal G P δ v h a ≤ stageActionVal G P δ w h a :=
  Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hvw (finiteChild G h a b)) hδ))
    ENNReal.toReal_nonneg

theorem optFin_nonneg_and_mono {m n : ℕ} [NeZero m] (G : RewardableZeroCounterGame m n)
    {Index : Type*} (P : FiniteSemimeasurePrior m n Index) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∀ k h, 0 ≤ optFin G P δ k h) ∧ ∀ h, Monotone (fun k => optFin G P δ k h) := by
  have hnn (k : ℕ) (h : History (Fin m) (Fin n)) : 0 ≤ optFin G P δ k h := by
    induction k generalizing h with
    | zero => exact le_rfl
    | succ k ih =>
      have hact : 0 ≤ stageActionVal G P δ (optFin G P δ k) h 0 :=
        Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg
          (add_nonneg (by exact_mod_cast G.payoff_nonneg 0 b) (mul_nonneg hδ (ih _)))
      exact hact.trans (Finset.le_sup' _ (Finset.mem_univ (0 : Fin m)))
  refine ⟨hnn, fun h => monotone_nat_of_le_succ fun k => ?_⟩
  induction k generalizing h with
  | zero => exact hnn 1 h
  | succ k ih =>
    rw [optFin, optFin]
    apply Finset.sup'_le
    intro a ha
    exact (stageActionVal_mono G P δ hδ ih h a).trans (Finset.le_sup' _ ha)

theorem optFin_le_inv {m n : ℕ} [NeZero m] (G : RewardableZeroCounterGame m n)
    {Index : Type*} (P : FiniteSemimeasurePrior m n Index)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (k : ℕ) (h : History (Fin m) (Fin n)) :
    optFin G P δ k h ≤ (1 - δ)⁻¹ := by
  have hBpos : 0 < (1 - δ)⁻¹ := inv_pos.mpr (sub_pos.mpr hδ1)
  have hBstep : 1 + δ * (1 - δ)⁻¹ = (1 - δ)⁻¹ := by
    have hne : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
    field_simp
    ring
  induction k generalizing h with
  | zero => exact hBpos.le
  | succ k ih =>
    rw [optFin]
    apply Finset.sup'_le
    intro a _
    calc
      stageActionVal G P δ (optFin G P δ k) h a
        ≤ ∑ b : Fin n, G.predictReal P h b * (1 - δ)⁻¹ := by
          refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hpay : (G.payoff a b : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one a b
          exact (add_le_add hpay (mul_le_mul_of_nonneg_left (ih _) hδ)).trans_eq hBstep
      _ = (∑ b : Fin n, G.predictReal P h b) * (1 - δ)⁻¹ := by rw [← Finset.sum_mul]
      _ ≤ (1 - δ)⁻¹ := mul_le_of_le_one_left hBpos.le (finite_predictReal_sum_le G P h)

theorem finiteValue_le_optFin {m n : ℕ} [NeZero m] (G : RewardableZeroCounterGame m n)
    {Index : Type*} (P : FiniteSemimeasurePrior m n Index) (ρ : Policy (Fin m) (Fin n))
    (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) (h : History (Fin m) (Fin n)) :
    G.finiteValue P ρ δ k h ≤ optFin G P δ k h := by
  induction k generalizing h with
  | zero => exact le_rfl
  | succ k ih =>
    calc
      G.finiteValue P ρ δ (k + 1) h
        ≤ ∑ a : Fin m, (ρ h a).toReal * optFin G P δ (k + 1) h := by
          rw [RewardableZeroCounterGame.finiteValue]
          refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          change stageActionVal G P δ (G.finiteValue P ρ δ k) h a ≤ _
          exact (stageActionVal_mono G P δ hδ ih h a).trans (Finset.le_sup' _ ha)
      _ = (∑ a : Fin m, (ρ h a).toReal) * optFin G P δ (k + 1) h := by rw [← Finset.sum_mul]
      _ = optFin G P δ (k + 1) h := by rw [finite_policy_toReal_sum, one_mul]

theorem optVal_bellman {m n : ℕ} [NeZero m] (G : RewardableZeroCounterGame m n)
    {Index : Type*} (P : FiniteSemimeasurePrior m n Index)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (h : History (Fin m) (Fin n)) :
    optVal G P δ h =
      Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
        (fun a : Fin m => stageActionVal G P δ (optVal G P δ) h a) := by
  have hbdd (w : History (Fin m) (Fin n)) : BddAbove (Set.range fun k => optFin G P δ k w) :=
    ⟨(1 - δ)⁻¹, by rintro _ ⟨k, rfl⟩; exact optFin_le_inv G P δ hδ hδ1 k w⟩
  have htend (w : History (Fin m) (Fin n)) :
      Tendsto (fun k => optFin G P δ k w) atTop (𝓝 (optVal G P δ w)) :=
    tendsto_atTop_ciSup ((optFin_nonneg_and_mono G P δ hδ).2 w) (hbdd w)
  have hsucc : Tendsto (fun k => optFin G P δ (k + 1) h) atTop (𝓝 (optVal G P δ h)) :=
    (htend h).comp (tendsto_add_atTop_nat 1)
  apply le_antisymm
  · apply le_of_tendsto' hsucc
    intro k
    rw [optFin]
    apply Finset.sup'_le
    intro a ha
    exact (stageActionVal_mono G P δ hδ (fun w => le_ciSup (hbdd w) k) h a).trans
      (Finset.le_sup' _ ha)
  · apply Finset.sup'_le
    intro a ha
    have hact : Tendsto (fun k => stageActionVal G P δ (optFin G P δ k) h a) atTop
        (𝓝 (stageActionVal G P δ (optVal G P δ) h a)) := by
      unfold stageActionVal
      exact tendsto_finsetSum _ fun b _ =>
        tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul (htend _)))
    exact le_of_tendsto_of_tendsto' hact hsucc fun k => Finset.le_sup' _ ha

theorem optVal_le_discountedValue_bellmanPolicy {m n : ℕ} [NeZero m]
    (G : RewardableZeroCounterGame m n) {Index : Type*} (P : FiniteSemimeasurePrior m n Index)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (h : History (Fin m) (Fin n)) :
    optVal G P δ h ≤ G.discountedValue P (bellmanPolicy G P δ) δ h := by
  let π := bellmanPolicy G P δ
  have hBnn : 0 ≤ (1 - δ)⁻¹ := (inv_pos.mpr (sub_pos.mpr hδ1)).le
  have hgap (k : ℕ) (w : History (Fin m) (Fin n)) :
      optVal G P δ w - G.finiteValue P π δ k w ≤ δ ^ k * (1 - δ)⁻¹ := by
    induction k generalizing w with
    | zero =>
      rw [RewardableZeroCounterGame.finiteValue, sub_zero, pow_zero, one_mul]
      exact ciSup_le fun k => optFin_le_inv G P δ hδ hδ1 k w
    | succ k ih =>
      let hex := Finset.exists_max_image (Finset.univ : Finset (Fin m))
        (fun a => stageActionVal G P δ (optVal G P δ) w a) ⟨0, Finset.mem_univ _⟩
      let a := Classical.choose hex
      have hπa : π w = PMF.pure a := rfl
      have hopt : optVal G P δ w = stageActionVal G P δ (optVal G P δ) w a := by
        rw [optVal_bellman G P δ hδ hδ1 w]
        exact le_antisymm (Finset.sup'_le _ _ (Classical.choose_spec hex).2)
          (Finset.le_sup' _ (Finset.mem_univ a))
      have hfin : G.finiteValue P π δ (k + 1) w =
          stageActionVal G P δ (G.finiteValue P π δ k) w a := by
        rw [RewardableZeroCounterGame.finiteValue, hπa, Finset.sum_eq_single a]
        · simp [stageActionVal, finiteChild]
        · intro d _ hd
          simp [PMF.pure_apply_of_ne _ _ hd]
        · simp
      rw [hopt, hfin, stageActionVal, stageActionVal, ← Finset.sum_sub_distrib]
      calc
        _ = ∑ b : Fin n, G.predictReal P w b *
            (δ * (optVal G P δ (finiteChild G w a b) -
              G.finiteValue P π δ k (finiteChild G w a b))) :=
          Finset.sum_congr rfl fun b _ => by ring
        _ ≤ ∑ b : Fin n, G.predictReal P w b * (δ ^ (k + 1) * (1 - δ)⁻¹) := by
          refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_left (ih _) hδ
        _ = (∑ b : Fin n, G.predictReal P w b) * (δ ^ (k + 1) * (1 - δ)⁻¹) := by
          rw [← Finset.sum_mul]
        _ ≤ δ ^ (k + 1) * (1 - δ)⁻¹ :=
          mul_le_of_le_one_left (mul_nonneg (pow_nonneg hδ _) hBnn)
            (finite_predictReal_sum_le G P w)
  have hbdd : BddAbove (Set.range fun k => G.finiteValue P π δ k h) :=
    ⟨(1 - δ)⁻¹, by
      rintro _ ⟨k, rfl⟩
      exact (finiteValue_le_optFin G P π δ hδ k h).trans (optFin_le_inv G P δ hδ hδ1 k h)⟩
  have hle (k : ℕ) : optVal G P δ h - δ ^ k * (1 - δ)⁻¹ ≤ G.discountedValue P π δ h := by
    have hfin : G.finiteValue P π δ k h ≤ G.discountedValue P π δ h := le_ciSup hbdd k
    linarith [hgap k h]
  have hlim : Tendsto (fun k : ℕ => optVal G P δ h - δ ^ k * (1 - δ)⁻¹) atTop
      (𝓝 (optVal G P δ h)) := by
    simpa only [zero_mul, sub_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ1).mul_const (1 - δ)⁻¹).const_sub
        (optVal G P δ h)
  exact le_of_tendsto' hlim hle

theorem exists_exact_bayes_optimal {m n : ℕ} [NeZero m] [NeZero n]
    (G : RewardableZeroCounterGame m n) {Index : Type*} (P : FiniteSemimeasurePrior m n Index)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ πStar : Policy (Fin m) (Fin n),
      ∀ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
        G.normalizedValue P ρ δ h ≤ G.normalizedValue P πStar δ h := by
  refine ⟨bellmanPolicy G P δ, fun h ρ => ?_⟩
  unfold RewardableZeroCounterGame.normalizedValue
  have hbdd : BddAbove (Set.range fun k => optFin G P δ k h) :=
    ⟨(1 - δ)⁻¹, by rintro _ ⟨k, rfl⟩; exact optFin_le_inv G P δ hδ hδ1 k h⟩
  have hρ : G.discountedValue P ρ δ h ≤ optVal G P δ h :=
    ciSup_le fun k => (finiteValue_le_optFin G P ρ δ hδ k h).trans (le_ciSup hbdd k)
  exact mul_le_mul_of_nonneg_left
    (hρ.trans (optVal_le_discountedValue_bellmanPolicy G P δ hδ hδ1 h))
    (sub_nonneg.mpr hδ1.le)

/-! ## Section 7: Top-level target and non-vacuity theorems -/

theorem t3_finite_proof : T3FiniteStatement := by
  intro m n hm hn U
  refine ⟨prefixFree_kraft U, ?_⟩
  dsimp only
  obtain ⟨q, hq⟩ :=
    U.prefixCompile (finiteMarkerCut (m := m) (n := n)) finiteMarkerCut_computable
  intro G
  obtain ⟨μ, v, γ, hμ0, hμ1, hμ, hv0, hv, hγ0, hγ1, hγ⟩ := finite_game_floors G
  let lam : ℝ := ((2 : ℝ) ^ q.length)⁻¹
  let a : ℝ := (μ / 8) * (lam * μ / 16) * γ / 128
  let eps : ℝ := min a ((1 / (2 * (m : ℝ))) * (lam * μ / 16)) / 2
  have hlam : 0 < lam := by
    dsimp only [lam]
    positivity
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have heps : 0 < eps := by
    dsimp only [eps]
    exact div_pos (lt_min ha (by positivity)) (by norm_num)
  exact ⟨eps, heps, fun δ hδ hδ1 π hπ =>
    utm_finite_dichotomy U (prefixFree_kraft U) q hq G μ v γ a
      hμ0 hμ1 hμ hv0 hv hγ0 hγ1 hγ rfl δ hδ hδ1 π hπ⟩

theorem t3_finite_non_vacuity : T3FiniteNonVacuityStatement := by
  let U := finiteCodeUTM 3 3
  let kraft := prefixFree_kraft U
  refine ⟨U, kraft, rpsGame, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact finiteCodeUTM_computable_weights 3 3 kraft
  · exact Policy.computable_pure (fun _ => (0 : Fin 3)) (Computable.const 0)
  · exact Policy.computable_pure (fun _ => (1 : Fin 3)) (Computable.const 1)
  · exact rps_reachable_loss kraft
  · intro δ hδ hδ1
    exact exists_exact_bayes_optimal rpsGame (utmPrior U kraft) δ hδ hδ1

end GrainOfTruth.Games.Finite
