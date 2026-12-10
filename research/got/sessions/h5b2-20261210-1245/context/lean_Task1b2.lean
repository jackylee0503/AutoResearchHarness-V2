import Library.GrainOfTruth.Games.FiniteGames

namespace GrainOfTruth.Games.Task1b2

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite

/-- Decode an `EncodedHistory` back to a `History` (left-inverse of `History.encode`). -/
def decodeHistory {Action Observation : Type*}
    (u : EncodedHistory Action Observation) : History Action Observation :=
  u.map fun (a, obs, rc) => (a, ⟨obs, rc.value⟩)

/-- Wrap an arbitrary (possibly stochastic / subprobability) opponent semimeasure `ν`
by a history preprocessor `f : EncodedHistory → EncodedHistory`. -/
noncomputable def wrapKernel {m n : ℕ}
    (f : EncodedHistory (Fin m) (Fin n) → EncodedHistory (Fin m) (Fin n))
    (ν : FiniteOpponentSemimeasure m n) : FiniteOpponentSemimeasure m n where
  moveMass h b := ν.moveMass (decodeHistory (f h.encode)) b
  mass_le_one h := ν.mass_le_one (decodeHistory (f h.encode))

/-- Every computable deterministic opponent strategy is included in `P` with strictly positive
prior weight. -/
def CoversComputablePureOpponents {m n : ℕ} {Index : Type}
    (P : FiniteSemimeasurePrior m n Index) : Prop :=
  ∀ move : EncodedHistory (Fin m) (Fin n) → Fin n,
    _root_.Computable move →
    ∃ i : Index, 0 < P.weight i ∧ P.kernel i = ofPureOpponent (fun h => move h.encode)

/-- Preprocessor self-dominance of a stochastic opponent semimeasure mixture `P`:
for every computable history preprocessor `f`, there exist a uniform constant `c > 0`
and an injective re-indexing `emb : Index → Index` such that every component `i` has its
wrapped stochastic kernel `wrapKernel f (P.kernel i)` present at `emb i` with weight at least
`c * P.weight i`. -/
def PreprocessorSelfDominating {m n : ℕ} {Index : Type}
    (P : FiniteSemimeasurePrior m n Index) : Prop :=
  ∀ f : EncodedHistory (Fin m) (Fin n) → EncodedHistory (Fin m) (Fin n),
    _root_.Computable f →
    ∃ (c : ℝ) (emb : Index → Index),
      0 < c ∧ Function.Injective emb ∧
        ∀ i : Index,
          ENNReal.ofReal c * P.weight i ≤ P.weight (emb i) ∧
          P.kernel (emb i) = wrapKernel f (P.kernel i)

/-- Task 1b + 2 (Stochastic Opponent / Self-Dominating Universal Mixture Impossibility). -/
def Task1b2Statement : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n]
    (Index : Type) (P : FiniteSemimeasurePrior m n Index),
    CoversComputablePureOpponents P →
    PreprocessorSelfDominating P →
    ∀ G : RewardableZeroCounterGame m n,
      ∃ ε : ℝ, 0 < ε ∧
        ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
          ∀ π : Policy (Fin m) (Fin n), π.Computable →
            ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
              ρ.Computable ∧
              0 < π.historyMass h ∧ 0 < G.evidence P h ∧
              G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h

namespace Aux_task1b2_small_discount

private lemma counter_prediction {m n : ℕ} [NeZero m] [NeZero n] {Index : Type}
    (G : RewardableZeroCounterGame m n) (P : FiniteSemimeasurePrior m n Index)
    (cover : CoversComputablePureOpponents P) (π : Policy (Fin m) (Fin n))
    (hπ : π.Computable) (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ (h : History (Fin m) (Fin n)) (a : Fin m),
      0 < π.historyMass h ∧ 0 < G.evidence P h ∧
        1 / (2 * (m : ℝ)) ≤ (π h a).toReal ∧
        1 - η ≤ G.predictReal P h (G.counterMove a) := by
  obtain ⟨select, hselect, hmass⟩ := hπ.exists_pure_selector
  let move : Enc m n → Fin n := fun u => G.counterMove (select u)
  have hcounter : _root_.Computable G.counterMove :=
    Computable.fin_app.comp (Computable.const G.counterMove) Computable.id
  obtain ⟨i, hi, hkernel⟩ := cover move (hcounter.comp hselect)
  have hβ : 0 < (1 : ℝ) / (2 * (m : ℝ)) := by
    have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    positivity
  have hselected (h : History (Fin m) (Fin n)) :
      1 / (2 * (m : ℝ)) ≤ (π h (select h.encode)).toReal := by
    simpa using hmass h
  let path : ℕ → History (Fin m) (Fin n) :=
    Nat.rec [] fun _ h => finiteChild G h (select h.encode) (move h.encode)
  have hreached (t : ℕ) : 0 < π.historyMass (path t) ∧
      G.historyMass (P.kernel i) (path t) = 1 := by
    induction t with
    | zero => simp [path, Policy.historyMass, RewardableZeroCounterGame.historyMass]
    | succ t ih =>
      constructor
      · have ha := (ENNReal.toReal_pos_iff.mp (hβ.trans_le (hselected (path t)))).1
        change 0 < π.historyMass (path t ++
          [(select (path t).encode, G.percept _ (move (path t).encode))])
        simpa only [Policy.historyMass, List.reverseRecOn_concat] using
          ENNReal.mul_pos ih.1.ne' ha.ne'
      · change G.historyMass (P.kernel i) (path t ++
          [(select (path t).encode, G.percept _ (move (path t).encode))]) = 1
        rw [RewardableZeroCounterGame.historyMass, List.reverseRecOn_concat]
        change G.historyMass (P.kernel i) (path t) *
          (if G.payoff (select (path t).encode) (move (path t).encode) =
              G.payoff (select (path t).encode) (move (path t).encode) then
            (P.kernel i).moveMass (path t) (move (path t).encode) else 0) = 1
        rw [ih.2, hkernel]
        simp [ofPureOpponent]
  have hfloor (t : ℕ) : P.weight i ≤ G.evidence P (path t) := by
    have hsingle := le_tsum (fun j => P.weight j * G.historyMass (P.kernel j) (path t)) i
    simpa [RewardableZeroCounterGame.evidence, (hreached t).2] using hsingle
  have htop (t : ℕ) : G.evidence P (path t) ≠ ⊤ :=
    ((finite_evidence_le_one G P (path t)).trans_lt ENNReal.one_lt_top).ne
  have hiReal : 0 < (P.weight i).toReal :=
    ENNReal.toReal_pos hi.ne' ((hfloor 0).trans_lt (lt_top_iff_ne_top.mpr (htop 0))).ne
  by_contra! hnone
  have hpredict (t : ℕ) : G.predictReal P (path t) (move (path t).encode) ≤ 1 - η :=
    (hnone (path t) (select (path t).encode) (hreached t).1 (hi.trans_le (hfloor t))
      (hselected (path t))).le
  -- If every prediction is small, evidence decays below the covered opponent's weight.
  have hdecay (t : ℕ) : evidenceReal G P (path t) ≤ (1 - η) ^ t := by
    induction t with
    | zero =>
      simpa only [evidenceReal, pow_zero, ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (finite_evidence_le_one G P (path 0))
    | succ t ih =>
      change evidenceReal G P (finiteChild G (path t) (select (path t).encode)
        (move (path t).encode)) ≤ (1 - η) ^ (t + 1)
      rw [← (finite_evidence_step G P (path t) (select (path t).encode)).1, pow_succ]
      exact mul_le_mul ih (hpredict t) ENNReal.toReal_nonneg (pow_nonneg (sub_nonneg.mpr hη₁) t)
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one hiReal (show 1 - η < 1 by linarith)
  exact (not_lt_of_ge ((ENNReal.toReal_mono (htop t) (hfloor t)).trans (hdecay t))) ht

private lemma one_step_gap {m n : ℕ} [NeZero m] [NeZero n] {Index : Type}
    (G : RewardableZeroCounterGame m n) (P : FiniteSemimeasurePrior m n Index)
    (π : Policy (Fin m) (Fin n)) (h : History (Fin m) (Fin n)) (a r : Fin m)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hg : β * α ≤ 1)
    (hweight : β ≤ (π h a).toReal)
    (hresponse : α ≤ (G.payoff r (G.counterMove a) : ℝ))
    (hbest : ∀ s, G.payoff s (G.counterMove a) ≤ G.payoff r (G.counterMove a))
    (hpredict : 1 - β * α / 4 ≤ G.predictReal P h (G.counterMove a))
    (δ : ℝ) :
    G.finiteValue P π δ 1 h + β * α / 2 ≤
      G.finiteValue P (fun _ => PMF.pure r) δ 1 h := by
  classical
  let b := G.counterMove a
  let p := G.predictReal P h
  let gap (c : Fin n) : ℝ := (G.payoff r c : ℝ) - stageReward G π h c
  have hrearrange (σ : Policy (Fin m) (Fin n)) :
      G.finiteValue P σ δ 1 h = ∑ c : Fin n, p c * stageReward G σ h c := by
    simp only [RewardableZeroCounterGame.finiteValue, mul_zero, add_zero, stageReward, p,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s _ => by ring
  have hpure (c : Fin n) : stageReward G (fun _ => PMF.pure r) h c = (G.payoff r c : ℝ) := by
    unfold stageReward
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      simp [PMF.pure_apply_of_ne _ _ hs]
    · simp
  have hgap (c : Fin n) : gap c =
      ∑ s : Fin m, (π h s).toReal * ((G.payoff r c : ℝ) - (G.payoff s c : ℝ)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, finite_policy_toReal_sum, one_mul]
    rfl
  have hgood : β * α ≤ gap b := by
    rw [hgap]
    calc
      β * α ≤ (π h a).toReal * ((G.payoff r b : ℝ) - (G.payoff a b : ℝ)) := by
        have hzero : (G.payoff a b : ℝ) = 0 := by exact_mod_cast G.counter_zero a
        rw [hzero, sub_zero]
        exact mul_le_mul hweight hresponse hα.le ENNReal.toReal_nonneg
      _ ≤ _ := Finset.single_le_sum
        (f := fun s => (π h s).toReal * ((G.payoff r b : ℝ) - (G.payoff s b : ℝ))) (fun s _ =>
        mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (by exact_mod_cast hbest s)))
        (Finset.mem_univ a)
  have hbad (c : Fin n) : -1 ≤ gap c := by
    rw [hgap]
    calc
      -1 = ∑ s : Fin m, (π h s).toReal * (-1) := by
        rw [← Finset.sum_mul, finite_policy_toReal_sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by
        have h₀ : (0 : ℝ) ≤ G.payoff r c := by exact_mod_cast G.payoff_nonneg r c
        have h₁ : (G.payoff s c : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one s c
        linarith) ENNReal.toReal_nonneg
  have hrest := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin n))) p (Finset.mem_univ b)
  have hrest_le : ∑ c ∈ Finset.univ.erase b, p c ≤ β * α / 4 := by
    have hsum : ∑ c : Fin n, p c ≤ 1 := finite_predictReal_sum_le G P h
    change 1 - β * α / 4 ≤ p b at hpredict
    linarith
  have hlarge : (3 : ℝ) / 4 ≤ p b := by
    change 1 - β * α / 4 ≤ p b at hpredict
    linarith
  have htotal : β * α / 2 ≤ ∑ c : Fin n, p c * gap c := by
    rw [← Finset.sum_erase_add (s := Finset.univ) (fun c => p c * gap c) (Finset.mem_univ b)]
    have hmain := mul_le_mul hlarge hgood (mul_nonneg hβ.le hα.le)
      (show 0 ≤ p b from ENNReal.toReal_nonneg)
    have hothers : -(∑ c ∈ Finset.univ.erase b, p c) ≤
        ∑ c ∈ Finset.univ.erase b, p c * gap c := by
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun c _ => by
        simpa using mul_le_mul_of_nonneg_left (hbad c) (show 0 ≤ p c from ENNReal.toReal_nonneg)
    linarith
  rw [hrearrange, hrearrange]
  simp_rw [hpure]
  simp only [gap, mul_sub, Finset.sum_sub_distrib] at htotal
  linarith

end Aux_task1b2_small_discount

theorem task1b2_small_discount : ∀ (m n : ℕ) [NeZero m] [NeZero n]
    (Index : Type) (P : FiniteSemimeasurePrior m n Index),
    CoversComputablePureOpponents P →
    PreprocessorSelfDominating P →
    ∀ G : RewardableZeroCounterGame m n,
      ∃ ε : ℝ, 0 < ε ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ δ : ℝ, 0 ≤ δ → δ < δ₀ →
          ∀ π : Policy (Fin m) (Fin n), π.Computable →
            ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
              ρ.Computable ∧
              0 < π.historyMass h ∧ 0 < G.evidence P h ∧
              G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h := by
  intro m n _ _ Index P cover _ G
  obtain ⟨α, _, _, hα, hα₁, hresponse, _⟩ := finite_game_floors G
  let β : ℝ := 1 / (2 * (m : ℝ))
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ₁ : β ≤ 1 := by
    dsimp [β]
    exact (div_le_iff₀ (show 0 < 2 * (m : ℝ) by linarith)).2 (by linarith)
  have hg : 0 < β * α := mul_pos hβ hα
  have hg₁ : β * α ≤ 1 := (mul_le_of_le_one_left hα.le hβ₁).trans hα₁
  refine ⟨β * α / 4, by positivity, β * α / 8, by positivity, ?_⟩
  intro δ hδ hsmall π hπ
  have hδ₁ : δ < 1 := by linarith
  obtain ⟨h, a, hreach, hevidence, hweight, hpredict⟩ :=
    Aux_task1b2_small_discount.counter_prediction G P cover π hπ (β * α / 4)
      (by positivity) (by linarith)
  obtain ⟨r, hr⟩ := Finite.exists_max (fun r : Fin m => G.payoff r (G.counterMove a))
  obtain ⟨s, hs⟩ := hresponse a
  have hrα : α ≤ (G.payoff r (G.counterMove a) : ℝ) :=
    hs.trans (by exact_mod_cast hr s)
  let ρ : Policy (Fin m) (Fin n) := fun _ => PMF.pure r
  refine ⟨h, ρ, Policy.computable_pure (fun _ => r) (Computable.const r), hreach, hevidence, ?_⟩
  have hgap := Aux_task1b2_small_discount.one_step_gap G P π h a r α β
    hα hβ hg₁ hweight hrα hr hpredict δ
  have hlo := (finite_to_infinite_window G P ρ δ hδ hδ₁ 1 h).1
  have hhi := (finite_to_infinite_window G P π δ hδ hδ₁ 1 h).2
  simp only [pow_one] at hhi
  have hscaled := mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hδ₁.le)
  have htail : δ * (β * α / 2) ≤ δ := mul_le_of_le_one_right hδ (by linarith)
  change (1 - δ) * G.finiteValue P (fun _ => PMF.pure r) δ 1 h ≤
    G.normalizedValue P ρ δ h at hlo
  linarith

namespace Aux_task1b2_near_one_deterministic

variable {m n : ℕ} {Index : Type}

abbrev H (m n : ℕ) := History (Fin m) (Fin n)

/-- Positive signed numerators have strictly positive even natural codes. -/
def keepRound (r : Fin m × Fin n × RationalCode) : Bool :=
  !(decide (0 < Encodable.encode r.2.2.1) &&
    decide (Encodable.encode r.2.2.1 % 2 = 0))

def cut (u : Enc m n) : Enc m n := u.takeWhile keepRound

lemma cut_computable : _root_.Computable (cut (m := m) (n := n)) := by
  have num : Primrec (fun r : Fin m × Fin n × RationalCode => Encodable.encode r.2.2.1) :=
    Primrec.encode.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have positive := (Primrec.nat_lt.comp (Primrec.const 0) num).decide
  have even := (Primrec.eq.comp (Primrec.nat_mod.comp num (Primrec.const 2))
    (Primrec.const 0)).decide
  exact (Primrec.list_takeWhile (Primrec.not.comp (Primrec.and.comp positive even))).to_comp

lemma decode_encode (h : H m n) : decodeHistory h.encode = h := by
  induction h with
  | nil => rfl
  | cons r h ih =>
    obtain ⟨a, ⟨b, q⟩⟩ := r
    simp [History.encode, decodeHistory] at ih ⊢
    exact ih

def Clean (h : H m n) : Prop := ∀ r ∈ h, r.2.reward = 0

lemma keep_zero (r : Fin m × Percept (Fin n)) (hr : r.2.reward = 0) :
    keepRound (r.1, r.2.observation, RationalCode.encode r.2.reward) = true := by
  change !(decide (0 < Encodable.encode (RationalCode.encode r.2.reward).1) &&
    decide (Encodable.encode (RationalCode.encode r.2.reward).1 % 2 = 0)) = true
  rw [hr]
  decide

lemma keep_not_pos (r : Fin m × Percept (Fin n)) (hr : 0 < r.2.reward) :
    keepRound (r.1, r.2.observation, RationalCode.encode r.2.reward) = false := by
  have hn := Rat.num_pos.mpr hr
  cases h : r.2.reward.num with
  | ofNat k =>
    have hk : 0 < k := by
      rw [h] at hn
      change (0 : ℤ) < (k : ℤ) at hn
      exact_mod_cast hn
    have hc : Encodable.encode (Int.ofNat k) = 2 * k := rfl
    unfold keepRound RationalCode.encode
    dsimp only
    rw [h, hc]
    simp [hk]
  | negSucc k => rw [h] at hn; omega

lemma cut_append (h : H m n) (hh : Clean h) (tail : H m n) :
    cut (h ++ tail).encode = h.encode ++ cut tail.encode := by
  have hk : ∀ r ∈ h.encode, keepRound r = true := by
    intro r hr
    rw [History.encode, List.mem_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    exact keep_zero x (hh x hx)
  simp only [cut, History.encode, List.map_append]
  exact List.takeWhile_append_of_pos hk

lemma cut_clean (h : H m n) (hh : Clean h) : cut h.encode = h.encode := by
  simpa [cut, History.encode] using cut_append h hh []

lemma cut_after_positive (h : H m n) (hh : Clean h) (x : Fin m × Percept (Fin n))
    (hx : 0 < x.2.reward) (tail : H m n) : cut (h ++ x :: tail).encode = h.encode := by
  rw [cut_append h hh]
  simp [cut, History.encode, keep_not_pos x hx]

lemma kernel_le_one (K : FiniteOpponentSemimeasure m n) (h : H m n) (b : Fin n) :
    K.moveMass h b ≤ 1 :=
  (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans (K.mass_le_one h)

lemma mass_child (G : RewardableZeroCounterGame m n) (K : FiniteOpponentSemimeasure m n)
    (h : H m n) (a : Fin m) (b : Fin n) :
    G.historyMass K (finiteChild G h a b) = G.historyMass K h * K.moveMass h b := by
  simp [finiteChild, RewardableZeroCounterGame.historyMass, RewardableZeroCounterGame.percept]

lemma policy_child (G : RewardableZeroCounterGame m n) (π : Policy (Fin m) (Fin n))
    (h : H m n) (a : Fin m) (b : Fin n) :
    π.historyMass (finiteChild G h a b) = π.historyMass h * π h a := by
  simp [finiteChild, Policy.historyMass]

lemma pure_at_reachable (G : RewardableZeroCounterGame m n) (π : Policy (Fin m) (Fin n))
    (hd : ∀ h, π.historyMass h = 0 ∨ π.historyMass h = 1)
    (h : H m n) (hh : π.historyMass h = 1) (a : Fin m) (b : Fin n)
    (ha : 0 < (π h a).toReal) : π h = PMF.pure a := by
  have hp := hd (finiteChild G h a b)
  rw [policy_child, hh, one_mul] at hp
  have ha1 : π h a = 1 := hp.resolve_left (by
    intro hz
    simp [hz] at ha)
  have hs := ((π h).apply_eq_one_iff a).mp ha1
  ext j
  by_cases hj : j = a
  · subst j
    rw [ha1, PMF.pure_apply_self]
  · rw [PMF.pure_apply_of_ne _ _ hj]
    exact ((π h).apply_eq_zero_iff j).mpr (by simpa [hs] using hj)

lemma wrapped_mass_clean (G : RewardableZeroCounterGame m n) (K : FiniteOpponentSemimeasure m n)
    (h : H m n) (hh : Clean h) :
    G.historyMass (wrapKernel cut K) h = G.historyMass K h := by
  induction h using List.reverseRecOn with
  | nil => simp [RewardableZeroCounterGame.historyMass]
  | append_singleton h r ih =>
    have hh' : Clean h := fun x hx => hh x (List.mem_append_left _ hx)
    simp only [RewardableZeroCounterGame.historyMass, List.reverseRecOn_concat]
    change G.historyMass (wrapKernel cut K) h * _ = G.historyMass K h * _
    rw [ih hh']
    simp [wrapKernel, cut_clean h hh', decode_encode]

lemma evidence_finite (G : RewardableZeroCounterGame m n) (P : FiniteSemimeasurePrior m n Index)
    (h : H m n) : G.evidence P h ≠ ⊤ :=
  ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne

lemma evidence_sums (G : RewardableZeroCounterGame m n) (P : FiniteSemimeasurePrior m n Index)
    (h : H m n) :
    HasSum (fun i => (P.weight i * G.historyMass (P.kernel i) h).toReal) (evidenceReal G P h) := by
  unfold evidenceReal
  rw [RewardableZeroCounterGame.evidence,
    ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top (evidence_finite G P h))]
  exact ENNReal.hasSum_toReal (evidence_finite G P h)

lemma evidence_child_le (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (h : H m n) (a : Fin m) (b : Fin n) :
    evidenceReal G P (finiteChild G h a b) ≤ evidenceReal G P h :=
  (Finset.single_le_sum (fun j _ => (show 0 ≤ evidenceReal G P (finiteChild G h a j) from ENNReal.toReal_nonneg))
    (Finset.mem_univ b)).trans (finite_evidence_step G P h a).2

lemma pure_value_step (G : RewardableZeroCounterGame m n) (P : FiniteSemimeasurePrior m n Index)
    (π : Policy (Fin m) (Fin n)) (δ : ℝ) (k : ℕ) (h : H m n) (a : Fin m)
    (ha : π h = PMF.pure a) :
    evidenceReal G P h * ((1 - δ) * G.finiteValue P π δ (k + 1) h) =
      ∑ b : Fin n, evidenceReal G P (finiteChild G h a b) *
        ((1 - δ) * (G.payoff a b : ℝ) +
          δ * ((1 - δ) * G.finiteValue P π δ k (finiteChild G h a b))) := by
  rw [RewardableZeroCounterGame.finiteValue, ha, Finset.sum_eq_single a]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← (finite_evidence_step G P h a).1 b]
    change _ = _ * (_ + δ * ((1 - δ) *
      G.finiteValue P π δ k (h ++ [(a, G.percept a b)])))
    ring
  · intro r _ hne
    rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero, zero_mul]
  · simp

lemma normalized_finite_le_one [NeZero m] [NeZero n] (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (π : Policy (Fin m) (Fin n))
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (k : ℕ) (h : H m n) :
    (1 - δ) * G.finiteValue P π δ k h ≤ 1 := by
  have hd := sub_pos.mpr hδ1
  simpa [hd.ne'] using mul_le_mul_of_nonneg_left
    ((finite_value_bounds G P π δ hδ hδ1).2.2 k h) hd.le

/-- The zero-reward continuation reserves at least `L` evidence at every depth. -/
lemma zero_path_upper [NeZero m] [NeZero n] (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (π : Policy (Fin m) (Fin n))
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (h : ℕ → H m n)
    (a : ℕ → Fin m) (b : ℕ → Fin n)
    (hstep : ∀ t, h (t + 1) = finiteChild G (h t) (a t) (b t))
    (hpure : ∀ t, π (h t) = PMF.pure (a t))
    (hzero : ∀ t, G.payoff (a t) (b t) = 0)
    (L : ℝ) (hL : ∀ t, L ≤ evidenceReal G P (h t)) (t : ℕ)
    (he : 0 < evidenceReal G P (h t)) :
    G.normalizedValue P π δ (h t) ≤ 1 - L / evidenceReal G P (h t) := by
  have hd := sub_pos.mpr hδ1
  let e := evidenceReal G P
  let F (k : ℕ) (u : H m n) := (1 - δ) * G.finiteValue P π δ k u
  have upper (k t : ℕ) : e (h t) * F k (h t) ≤ e (h t) - L := by
    induction k generalizing t with
    | zero => simpa [F, RewardableZeroCounterGame.finiteValue] using sub_nonneg.mpr (hL t)
    | succ k ih =>
      let child (j : Fin n) := finiteChild G (h t) (a t) j
      let summand (j : Fin n) := e (child j) *
        ((1 - δ) * (G.payoff (a t) j : ℝ) + δ * F k (child j))
      have hsum : e (h t) * F (k + 1) (h t) = ∑ j : Fin n, summand j :=
        pure_value_step G P π δ k (h t) (a t) (hpure t)
      have hdisting : summand (b t) ≤ e (child (b t)) - L := by
        change e (child (b t)) * ((1 - δ) * (G.payoff (a t) (b t) : ℝ) +
          δ * F k (child (b t))) ≤ _
        rw [hzero t, Rat.cast_zero, mul_zero, zero_add, show child (b t) = h (t + 1) from (hstep t).symm, mul_left_comm]
        exact (mul_le_mul_of_nonneg_left (ih (t + 1)) hδ).trans
          (mul_le_of_le_one_left (sub_nonneg.mpr (hL (t + 1))) hδ1.le)
      have hother (j : Fin n) : summand j ≤ e (child j) := by
        apply mul_le_of_le_one_right ENNReal.toReal_nonneg
        have hpay : (G.payoff (a t) j : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one (a t) j
        have hF : F k (child j) ≤ 1 := normalized_finite_le_one G P π δ hδ hδ1 k _
        calc
          _ ≤ (1 - δ) * 1 + δ * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hpay hd.le)
              (mul_le_mul_of_nonneg_left hF hδ)
          _ = 1 := by ring
      rw [hsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (b t))]
      have hs := Finset.sum_le_sum (s := Finset.univ.erase (b t)) (fun j _ => hother j)
      have ht := (finite_evidence_step G P (h t) (a t)).2
      change ∑ j : Fin n, e (child j) ≤ e (h t) at ht
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (b t))] at ht
      linarith
  unfold RewardableZeroCounterGame.normalizedValue RewardableZeroCounterGame.discountedValue
  rw [Real.mul_iSup_of_nonneg hd.le]
  apply ciSup_le
  intro k
  change F k (h t) ≤ 1 - L / e (h t)
  have heq : 1 - L / e (h t) = (e (h t) - L) / e (h t) := by
    field_simp [show e (h t) ≠ 0 from he.ne']
  rw [heq, le_div_iff₀ he, mul_comm]
  exact upper k t

lemma positive_path_lower [NeZero m] [NeZero n] (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (π : Policy (Fin m) (Fin n))
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (h : ℕ → H m n)
    (a : Fin m) (b : Fin n) (hstep : ∀ t, h (t + 1) = finiteChild G (h t) a b)
    (hpure : ∀ t, π (h t) = PMF.pure a) (g : ℝ) (hg : 0 ≤ g)
    (hpay : g ≤ (G.payoff a b : ℝ)) (L : ℝ) (N : ℕ)
    (hL : ∀ t ≤ N, L ≤ evidenceReal G P (h t)) :
    L * g * (1 - δ ^ N) ≤ evidenceReal G P (h 0) * G.normalizedValue P π δ (h 0) := by
  have hd := sub_pos.mpr hδ1
  let e := evidenceReal G P
  let F (k : ℕ) (u : H m n) := (1 - δ) * G.finiteValue P π δ k u
  have lower (k t : ℕ) (hkt : t + k ≤ N) :
      L * g * (1 - δ ^ k) ≤ e (h t) * F k (h t) := by
    induction k generalizing t with
    | zero => simp [F, RewardableZeroCounterGame.finiteValue]
    | succ k ih =>
      rw [pure_value_step G P π δ k (h t) a (hpure t)]
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ b))
      · change _ ≤ e (finiteChild G (h t) a b) *
          ((1 - δ) * (G.payoff a b : ℝ) + δ * F k (finiteChild G (h t) a b))
        rw [← hstep t]
        have hterm : L * g ≤ e (h (t + 1)) * (G.payoff a b : ℝ) :=
          (mul_le_mul_of_nonneg_right (hL (t + 1) (by omega)) hg).trans
            (mul_le_mul_of_nonneg_left hpay ENNReal.toReal_nonneg)
        have hnow := mul_le_mul_of_nonneg_left hterm hd.le
        have hfuture := mul_le_mul_of_nonneg_left (ih (t + 1) (by omega)) hδ
        rw [pow_succ]
        linarith only [hnow, hfuture]
      · exact mul_nonneg ENNReal.toReal_nonneg (add_nonneg
          (mul_nonneg hd.le (by exact_mod_cast G.payoff_nonneg a j))
          (mul_nonneg hδ (mul_nonneg hd.le
            ((finite_value_bounds G P π δ hδ hδ1).1 k _))))
  exact (lower N 0 (by omega)).trans (mul_le_mul_of_nonneg_left
    (finite_to_infinite_window G P π δ hδ hδ1 N (h 0)).1 ENNReal.toReal_nonneg)

noncomputable def repeated (G : RewardableZeroCounterGame m n) (h : H m n)
    (a : Fin m) (b : Fin n) (k : ℕ) : H m n :=
  h ++ List.replicate k (a, G.percept a b)

lemma repeated_step (G : RewardableZeroCounterGame m n) (h : H m n)
    (a : Fin m) (b : Fin n) (k : ℕ) :
    repeated G h a b (k + 1) = finiteChild G (repeated G h a b k) a b := by
  simp [repeated, finiteChild, List.replicate_succ', List.append_assoc]

lemma wrapped_mass_repeated (G : RewardableZeroCounterGame m n)
    (K : FiniteOpponentSemimeasure m n) (h : H m n) (hh : Clean h)
    (a : Fin m) (b : Fin n) (hab : 0 < G.payoff a b) (k : ℕ) :
    G.historyMass (wrapKernel cut K) (repeated G h a b k) =
      G.historyMass K h * K.moveMass h b ^ k := by
  induction k with
  | zero => simpa [repeated] using wrapped_mass_clean G K h hh
  | succ k ih =>
    have hcut : cut (repeated G h a b k).encode = h.encode := by
      cases k with
      | zero => simpa [repeated] using cut_clean h hh
      | succ k =>
        rw [repeated, List.replicate_succ]
        exact cut_after_positive h hh (a, G.percept a b) hab _
    rw [repeated_step, mass_child, ih, pow_succ, ← mul_assoc]
    simp [wrapKernel, hcut, decode_encode, mul_assoc]

/-- Sum the componentwise Bernoulli bound over the injectively wrapped kernels. -/
lemma repeated_evidence_lower (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (c : ℝ) (hc : 0 < c)
    (emb : Index → Index) (he : Function.Injective emb)
    (hw : ∀ i, ENNReal.ofReal c * P.weight i ≤ P.weight (emb i) ∧
      P.kernel (emb i) = wrapKernel cut (P.kernel i))
    (h : H m n) (hh : Clean h) (a r : Fin m) (b : Fin n)
    (hr : 0 < G.payoff r b) (k : ℕ) :
    c * (evidenceReal G P h -
      (k : ℝ) * (evidenceReal G P h - evidenceReal G P (finiteChild G h a b))) ≤
      evidenceReal G P (repeated G h r b k) := by
  let w (u : H m n) (i : Index) := (P.weight i * G.historyMass (P.kernel i) u).toReal
  let u := repeated G h r b k
  let v := finiteChild G h a b
  have hs (x : H m n) : HasSum (w x) (evidenceReal G P x) := evidence_sums G P x
  have hl := ((hs h).sub (((hs h).sub (hs v)).mul_left (k : ℝ))).mul_left c
  rw [← hl.tsum_eq, ← (hs u).tsum_eq]
  refine hl.summable.tsum_le_tsum_of_inj emb he (fun i _ => ENNReal.toReal_nonneg) ?_
    (hs u).summable
  intro i
  let p := ((P.kernel i).moveMass h b).toReal
  have hv : w v i = w h i * p := by
    simp [w, v, p, mass_child, ENNReal.toReal_mul, mul_assoc]
  have hpow : 1 + (k : ℝ) * (p - 1) ≤ p ^ k :=
    one_add_mul_sub_le_pow (show -1 ≤ p from (by norm_num : (-1 : ℝ) ≤ 0).trans ENNReal.toReal_nonneg) k
  have hpoint : c * (w h i - (k : ℝ) * (w h i - w v i)) ≤ c * w h i * p ^ k := by
    rw [hv]
    calc
      _ = (c * w h i) * (1 + (k : ℝ) * (p - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg hc.le ENNReal.toReal_nonneg)
  refine hpoint.trans ?_
  have hwt : (ENNReal.ofReal c * P.weight i) *
      G.historyMass (P.kernel (emb i)) u ≤ P.weight (emb i) *
      G.historyMass (P.kernel (emb i)) u := mul_le_mul' (hw i).1 le_rfl
  have hfin : P.weight (emb i) * G.historyMass (P.kernel (emb i)) u ≠ ⊤ :=
    ne_top_of_tsum_ne_top (evidence_finite G P u) (emb i)
  have hbound := ENNReal.toReal_mono hfin hwt
  change _ ≤ (P.weight (emb i) * G.historyMass (P.kernel (emb i)) u).toReal
  have hwrapped : G.historyMass (P.kernel (emb i)) u =
      G.historyMass (P.kernel i) h * (P.kernel i).moveMass h b ^ k := by
    rw [(hw i).2]
    exact wrapped_mass_repeated G (P.kernel i) h hh r b hr k
  rw [hwrapped] at hbound ⊢
  simpa only [w, p, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc.le,
    mul_assoc] using hbound

end Aux_task1b2_near_one_deterministic

lemma task1b2_near_one_deterministic : ∀ (m n : ℕ) [NeZero m] [NeZero n]
    (Index : Type) (P : FiniteSemimeasurePrior m n Index),
    CoversComputablePureOpponents P →
    PreprocessorSelfDominating P →
    ∀ G : RewardableZeroCounterGame m n,
      ∃ δ₁ : ℝ, δ₁ < 1 ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ δ : ℝ, δ₁ ≤ δ → δ < 1 →
          ∀ π : Policy (Fin m) (Fin n), π.Computable →
            (∀ h : History (Fin m) (Fin n), π.historyMass h = 0 ∨ π.historyMass h = 1) →
            ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
              ρ.Computable ∧
              0 < π.historyMass h ∧ 0 < G.evidence P h ∧
              G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h := by
  intro m n _ _ Index P hcover hself G
  open Aux_task1b2_near_one_deterministic in
  classical
  obtain ⟨c, emb, hc, hemb, hw⟩ := hself cut cut_computable
  obtain ⟨g, _, _, hg, _, hresponse, _⟩ := finite_game_floors G
  refine ⟨0, zero_lt_one, c * g / 8, by positivity, ?_⟩
  intro δ hδ hδ1 π hπ hdet
  obtain ⟨select, hselect, hselectMass⟩ := hπ.exists_pure_selector
  let move : Enc m n → Fin n := G.counterMove ∘ select
  obtain ⟨i, hi, hkernel⟩ := hcover move ((Primrec.dom_finite G.counterMove).to_comp.comp hselect)
  let h : ℕ → H m n := Nat.rec [] fun _ u =>
    finiteChild G u (select u.encode) (move u.encode)
  let a (t : ℕ) := select (h t).encode
  let b (t : ℕ) := move (h t).encode
  have hstep (t : ℕ) : h (t + 1) = finiteChild G (h t) (a t) (b t) := rfl
  have hzero (t : ℕ) : G.payoff (a t) (b t) = 0 := G.counter_zero (a t)
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hpos (t : ℕ) : 0 < (π (h t) (a t)).toReal := by
    refine lt_of_lt_of_le ?_ (hselectMass (h t))
    rw [Fintype.card_fin]
    positivity
  have hreach (t : ℕ) : π.historyMass (h t) = 1 := by
    induction t with
    | zero => simp [h, Policy.historyMass]
    | succ t ih =>
      rw [hstep, policy_child, ih, one_mul,
        pure_at_reachable G π hdet (h t) ih (a t) (b t) (hpos t), PMF.pure_apply_self]
  have hpure (t : ℕ) : π (h t) = PMF.pure (a t) :=
    pure_at_reachable G π hdet (h t) (hreach t) (a t) (b t) (hpos t)
  have hclean (t : ℕ) : Clean (h t) := by
    induction t with
    | zero => simp [h, Clean]
    | succ t ih =>
      intro x hx
      rw [hstep, finiteChild, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ih x hx
      · exact hzero t
  have hmass (t : ℕ) : G.historyMass (P.kernel i) (h t) = 1 := by
    induction t with
    | zero => simp [h, RewardableZeroCounterGame.historyMass]
    | succ t ih =>
      rw [hstep, mass_child, ih, one_mul, hkernel]
      simp [ofPureOpponent, b]
  have hweight (t : ℕ) : P.weight i ≤ G.evidence P (h t) := by
    simpa [RewardableZeroCounterGame.evidence, hmass t] using
      (le_tsum (fun j => P.weight j * G.historyMass (P.kernel j) (h t)) i)
  have hiReal : 0 < (P.weight i).toReal :=
    ENNReal.toReal_pos hi.ne' (ne_top_of_le_ne_top (evidence_finite G P (h 0)) (hweight 0))
  let e (t : ℕ) := evidenceReal G P (h t)
  let L : ℝ := ⨅ t : ℕ, e t
  have heFloor (t : ℕ) : (P.weight i).toReal ≤ e t :=
    ENNReal.toReal_mono (evidence_finite G P (h t)) (hweight t)
  have hL : 0 < L := hiReal.trans_le (le_ciInf heFloor)
  have hLe (t : ℕ) : L ≤ e t :=
    ciInf_le ⟨(P.weight i).toReal, by rintro _ ⟨j, rfl⟩; exact heFloor j⟩ t
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hδ1
  have hKpos : 0 < K := by
    by_contra! hKzero
    have : K = 0 := by omega
    rw [this, pow_zero] at hK
    norm_num at hK
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  let η : ℝ := min (c * g / 8) (1 / (2 * (K : ℝ)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨t, ht⟩ := exists_lt_of_ciInf_lt (f := e)
    (show L < L + η * L from lt_add_of_pos_right _ (mul_pos hη hL))
  have het : 0 < e t := hL.trans_le (hLe t)
  have hclose : e t - L < η * e t := by
    have := mul_le_mul_of_nonneg_left (hLe t) hη.le
    linarith
  have hu := zero_path_upper G P π δ hδ hδ1 h a b hstep hpure hzero L hLe t het
  have hratio : 1 - L / e t < η := by
    rw [show 1 - L / e t = (e t - L) / e t by field_simp [het.ne']]
    exact (div_lt_iff₀ het).mpr hclose
  have hsmall : G.normalizedValue P π δ (h t) < c * g / 8 :=
    hu.trans_lt (hratio.trans_le (min_le_left (c * g / 8) (1 / (2 * (K : ℝ)))))
  obtain ⟨r, hr⟩ := hresponse (a t)
  have hrpos : 0 < G.payoff r (b t) := by exact_mod_cast hg.trans_le hr
  let ρ : Policy (Fin m) (Fin n) := fun _ => PMF.pure r
  let u := repeated G (h t) r (b t)
  have hgap : e t - e (t + 1) < e t / (2 * (K : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right (min_le_right (c * g / 8)
      (1 / (2 * (K : ℝ)))) het.le
    rw [one_div_mul_eq_div] at hm
    have := hLe (t + 1)
    linarith
  have hloss : (K : ℝ) * (e t - e (t + 1)) ≤ e t / 2 := by
    have hlt := (lt_div_iff₀ (show 0 < 2 * (K : ℝ) by positivity)).mp hgap
    linarith
  have hmono : Antitone (fun s => evidenceReal G P (u s)) :=
    antitone_nat_of_succ_le fun s => by
      change evidenceReal G P (repeated G (h t) r (b t) (s + 1)) ≤ _
      rw [repeated_step]
      exact evidence_child_le G P (u s) r (b t)
  have hfloor (s : ℕ) (hs : s ≤ K) : c * e t / 2 ≤ evidenceReal G P (u s) := by
    have hbound := repeated_evidence_lower G P c hc emb hemb hw (h t)
      (hclean t) (a t) r (b t) hrpos K
    rw [← hstep t] at hbound
    change c * (e t - (K : ℝ) * (e t - e (t + 1))) ≤ evidenceReal G P (u K) at hbound
    have := mul_le_mul_of_nonneg_left hloss hc.le
    exact (show c * e t / 2 ≤ evidenceReal G P (u K) by linarith).trans (hmono hs)
  have hv := positive_path_lower G P ρ δ hδ hδ1 u r (b t)
    (repeated_step G (h t) r (b t)) (fun _ => rfl) g hg.le hr (c * e t / 2) K hfloor
  have hroot : u 0 = h t := by simp [u, repeated]
  rw [hroot] at hv
  change c * e t / 2 * g * (1 - δ ^ K) ≤ e t * G.normalizedValue P ρ δ (h t) at hv
  have hlarge : c * g / 4 ≤ G.normalizedValue P ρ δ (h t) := by
    apply le_of_mul_le_mul_left _ het
    calc
      e t * (c * g / 4) = (c * e t / 2 * g) * (1 / 2) := by ring
      _ ≤ (c * e t / 2 * g) * (1 - δ ^ K) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := hv
  refine ⟨h t, ρ, Policy.computable_pure (fun _ => r) (Computable.const r), ?_,
    hi.trans_le (hweight t), ?_⟩
  · rw [hreach t]
    exact zero_lt_one
  · linarith

lemma n6_nondet_witness {m n : ℕ} [NeZero m] [NeZero n] (π : Policy (Fin m) (Fin n))
    (hnd : ¬ ∀ h : History (Fin m) (Fin n), π.historyMass h = 0 ∨ π.historyMass h = 1) :
    ∃ h₀ : History (Fin m) (Fin n), π.historyMass h₀ ≠ 0 ∧ π.historyMass h₀ ≠ 1 := by
  classical
  by_contra noWitness
  apply hnd
  intro h
  by_cases zero : π.historyMass h = 0
  · exact Or.inl zero
  · apply Or.inr
    by_contra notOne
    exact noWitness ⟨h, zero, notOne⟩

namespace Aux_n8_uniform_deviation_without_randomizing_history

variable {m n : ℕ}

private lemma decode_encode (h : History (Fin m) (Fin n)) : decodeHistory h.encode = h := by
  induction h with
  | nil => rfl
  | cons r h ih =>
    obtain ⟨a, ⟨b, q⟩⟩ := r
    simp [History.encode, decodeHistory] at ih ⊢
    exact ih

private lemma marker_floor {Index : Type}
    (P : FiniteSemimeasurePrior m n Index) (cover : CoversComputablePureOpponents P)
    (G : RewardableZeroCounterGame m n) (π : Policy (Fin m) (Fin n))
    (select : Enc m n → Fin m) (moveSelect : Enc m n → Fin n)
    (hm : _root_.Computable moveSelect)
    (hmv : ∀ h : History (Fin m) (Fin n), Games.FullLengthPrior.marker h.length →
      moveSelect h.encode = G.counterMove (select h.encode)) :
    let move := fun h : History (Fin m) (Fin n) => moveSelect h.encode
    ∃ c : ℝ, 0 < c ∧ (∀ h, MarkerTree G π select move h → c ≤ evidenceReal G P h) ∧
      ∀ a : ℝ, 0 < a → ∃ h, MarkerTree G π select move h ∧ 1 - a < c / evidenceReal G P h := by
  intro move
  obtain ⟨p, hp, hkernel⟩ := cover moveSelect hm
  have hweight : P.weight p ≤ 1 :=
    (le_tsum P.weight p).trans P.total_le_one
  have hweightPos : 0 < (P.weight p).toReal := by
    apply ENNReal.toReal_pos_iff.mpr
    exact ⟨hp, hweight.trans_lt ENNReal.one_lt_top⟩
  have hfloor (h : History (Fin m) (Fin n)) (hh : MarkerTree G π select move h) :
      (P.weight p).toReal ≤ evidenceReal G P h := by
    have hmass := (marker_tree_invariants G π select move hmv h hh).2.2
    apply ENNReal.toReal_mono ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne
    calc
      P.weight p = P.weight p * G.historyMass (P.kernel p) h := by
        rw [hkernel, hmass, mul_one]
      _ ≤ G.evidence P h := le_tsum (fun i => P.weight i * G.historyMass (P.kernel i) h) p
  -- The infimum bounds every continuation in the tree, including off the chosen path.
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
private lemma wrapped_history_mass (G : RewardableZeroCounterGame m n)
    (K : FiniteOpponentSemimeasure m n) (h u : History (Fin m) (Fin n))
    (hh : markerClean h) (hu : u <+: h) :
    G.historyMass (wrapKernel finiteMarkerCut K) u = G.historyMass K u := by
  induction u using List.reverseRecOn with
  | nil => simp [RewardableZeroCounterGame.historyMass]
  | append_singleton past round ih =>
    have hp : past <+: h := (List.prefix_append past [round]).trans hu
    simp only [RewardableZeroCounterGame.historyMass, List.reverseRecOn_concat]
    change G.historyMass (wrapKernel finiteMarkerCut K) past * _ = G.historyMass K past * _
    rw [ih hp]
    simp only [wrapKernel, finiteMarkerCut_prefix h past hh hp, decode_encode]

private lemma persistent_component_bound [NeZero m] [NeZero n]
    (G : RewardableZeroCounterGame m n) (K : FiniteOpponentSemimeasure m n)
    (r : Fin m) (b : Fin n) (μ δ x : ℝ)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ (G.payoff r b : ℝ))
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (N : ℕ) (h : History (Fin m) (Fin n))
    (hk : (K.moveMass h b).toReal = x)
    (hpersist : ∀ tail, (K.moveMass (finiteChild G h r b ++ tail) b).toReal = x) :
    (1 - δ ^ N) * μ * x ^ N ≤
      (1 - δ) * componentFinite G K (fun _ => PMF.pure r) δ N h := by
  induction N generalizing h with
  | zero => simp [componentFinite]
  | succ N ih =>
    have ht := ih (finiteChild G h r b)
      (by simpa only [List.append_nil] using hpersist [])
      (fun tail => by
        simpa only [finiteChild, List.append_assoc, List.cons_append, List.nil_append] using
          hpersist ((r, G.percept r b) :: tail))
    rw [componentFinite, Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
    · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
      have hsum := Finset.single_le_sum (f := fun b' : Fin n => (K.moveMass h b').toReal *
          ((G.payoff r b' : ℝ) + δ *
            componentFinite G K (fun _ => PMF.pure r) δ N (finiteChild G h r b')))
        (fun b' _ => mul_nonneg ENNReal.toReal_nonneg
          (add_nonneg (by exact_mod_cast G.payoff_nonneg r b')
            (mul_nonneg hδ (component_finite_bound G K _ δ hδ hδ1 N _).1)))
        (Finset.mem_univ b)
      change _ ≤ (1 - δ) * (∑ b' : Fin n, (K.moveMass h b').toReal *
        ((G.payoff r b' : ℝ) + δ *
          componentFinite G K (fun _ => PMF.pure r) δ N (finiteChild G h r b')))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hδ1.le))
      rw [hk]
      have hnow : (1 - δ) * μ * x ^ N ≤ (1 - δ) * (G.payoff r b : ℝ) :=
        (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hδ1.le) hμ0)
          (pow_le_one₀ hx hx1)).trans
            (mul_le_mul_of_nonneg_left hμ (sub_nonneg.mpr hδ1.le))
      calc
        _ = x * ((1 - δ) * μ * x ^ N + δ * ((1 - δ ^ N) * μ * x ^ N)) := by
          rw [pow_succ δ, pow_succ x]
          ring
        _ ≤ x * ((1 - δ) * (G.payoff r b : ℝ) +
            δ * ((1 - δ) * componentFinite G K (fun _ => PMF.pure r) δ N
              (finiteChild G h r b))) :=
          mul_le_mul_of_nonneg_left (add_le_add hnow (mul_le_mul_of_nonneg_left ht hδ)) hx
        _ = _ := by ring
    · intro a _ ha
      rw [PMF.pure_apply_of_ne _ _ ha, ENNReal.toReal_zero, zero_mul]

private lemma wrapped_marker_bound [NeZero m] [NeZero n] {Index : Type}
    (G : RewardableZeroCounterGame m n) (P : FiniteSemimeasurePrior m n Index)
    (c : ℝ) (hc : 0 < c) (emb : Index → Index) (hinj : Function.Injective emb)
    (hw : ∀ i, ENNReal.ofReal c * P.weight i ≤ P.weight (emb i) ∧
      P.kernel (emb i) = wrapKernel finiteMarkerCut (P.kernel i))
    (h : History (Fin m) (Fin n)) (hh : markerClean h)
    (hm : Games.FullLengthPrior.marker h.length) (s r : Fin m) (b : Fin n)
    (μ : ℝ) (hμ0 : 0 < μ) (hμ : μ ≤ (G.payoff r b : ℝ))
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (N : ℕ)
    (he : 0 < evidenceReal G P h) :
    c * ((1 - δ ^ N) * μ) *
      (1 - (N : ℝ) * (1 - evidenceReal G P (finiteChild G h s b) / evidenceReal G P h)) ≤
      G.normalizedValue P (fun _ => PMF.pure r) δ h := by
  let ρ : Policy (Fin m) (Fin n) := fun _ => PMF.pure r
  let e := evidenceReal G P h
  let u := finiteChild G h s b
  let w (v : History (Fin m) (Fin n)) (i : Index) :=
    (P.weight i * G.historyMass (P.kernel i) v).toReal
  let A := (1 - δ ^ N) * μ
  have hA : 0 ≤ A := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hδ hδ1.le)) hμ0.le
  have hwSum (v : History (Fin m) (Fin n)) : HasSum (w v) (evidenceReal G P v) := by
    have hfin : G.evidence P v ≠ ⊤ :=
      ((finite_evidence_le_one G P v).trans_lt ENNReal.one_lt_top).ne
    change HasSum (w v) (∑' i, P.weight i * G.historyMass (P.kernel i) v).toReal
    rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin)]
    exact ENNReal.hasSum_toReal hfin
  let f (i : Index) := w h i * ((1 - δ) * componentFinite G (P.kernel i) ρ δ N h)
  have hfSum : HasSum f (e * ((1 - δ) * G.finiteValue P ρ δ N h)) := by
    simpa only [f, w, e, mul_left_comm (1 - δ)] using
      (weighted_finiteValue_eq G P ρ δ hδ hδ1 N h).mul_left (1 - δ)
  have hf (i : Index) : 0 ≤ f i := mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (sub_nonneg.mpr hδ1.le)
      (component_finite_bound G (P.kernel i) ρ δ hδ hδ1 N h).1)
  have hreward : 0 < G.payoff r b := by exact_mod_cast hμ0.trans_le hμ
  have hpoint (i : Index) :
      c * A * (w h i - (N : ℝ) * (w h i - w u i)) ≤ f (emb i) := by
    let x := ((P.kernel i).moveMass h b).toReal
    have hx : 0 ≤ x := ENNReal.toReal_nonneg
    have hx1 : x ≤ 1 := by
      rw [← ENNReal.toReal_one]
      apply ENNReal.toReal_mono ENNReal.one_ne_top
      exact (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans
        ((P.kernel i).mass_le_one h)
    have hwu : w u i = w h i * x := by
      simp [w, u, x, finiteChild, RewardableZeroCounterGame.historyMass,
        RewardableZeroCounterGame.percept, ENNReal.toReal_mul, mul_assoc]
    -- Bound the repeated-column mass by an affine function of the one-step mass.
    have hpow : 1 + (N : ℝ) * (x - 1) ≤ x ^ N :=
      one_add_mul_sub_le_pow ((by norm_num : (-1 : ℝ) ≤ 0).trans hx) N
    have hroot : ((P.kernel (emb i)).moveMass h b).toReal = x := by
      rw [(hw i).2]
      simp only [wrapKernel, finiteMarkerCut_prefix h h hh List.prefix_rfl, decode_encode, x]
    have hpersist (tail : History (Fin m) (Fin n)) :
        ((P.kernel (emb i)).moveMass (finiteChild G h r b ++ tail) b).toReal = x := by
      rw [(hw i).2]
      simp only [wrapKernel, finiteChild,
        finiteMarkerCut_after_pos h (r, G.percept r b) hh hm hreward tail, decode_encode, x]
    have hvalue := persistent_component_bound G (P.kernel (emb i)) r b μ δ x
      hμ0.le hμ hδ hδ1 hx hx1 N h hroot hpersist
    have hweight : c * w h i ≤ w h (emb i) := by
      have hmass : G.historyMass (P.kernel (emb i)) h = G.historyMass (P.kernel i) h := by
        rw [(hw i).2, wrapped_history_mass G _ h h hh List.prefix_rfl]
      have hfin : P.weight (emb i) * G.historyMass (P.kernel (emb i)) h ≠ ⊤ :=
        ne_top_of_tsum_ne_top
          ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne (emb i)
      have hle := ENNReal.toReal_mono hfin
        (mul_le_mul' (hw i).1 (hmass.ge))
      simpa only [w, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, mul_assoc] using hle
    rw [hwu]
    calc
      _ = (c * w h i * A) * (1 + (N : ℝ) * (x - 1)) := by ring
      _ ≤ (c * w h i * A) * x ^ N :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg hc.le ENNReal.toReal_nonneg) hA)
      _ = (c * w h i) * (A * x ^ N) := by ring
      _ ≤ f (emb i) :=
        mul_le_mul hweight hvalue (mul_nonneg hA (pow_nonneg hx _)) ENNReal.toReal_nonneg
  have hsum := ((hwSum h).sub (((hwSum h).sub (hwSum u)).mul_left (N : ℝ))).mul_left (c * A)
  have hscaled : c * A * (e - (N : ℝ) * (e - evidenceReal G P u)) ≤
      e * G.normalizedValue P ρ δ h := by
    calc
      _ = ∑' i, c * A * (w h i - (N : ℝ) * (w h i - w u i)) := hsum.tsum_eq.symm
      _ ≤ ∑' i, f (emb i) :=
        hsum.summable.tsum_le_tsum hpoint (hfSum.summable.comp_injective hinj)
      _ ≤ ∑' i, f i := tsum_comp_le_tsum_of_inj hfSum.summable hf hinj
      _ = e * ((1 - δ) * G.finiteValue P ρ δ N h) := hfSum.tsum_eq
      _ ≤ e * G.normalizedValue P ρ δ h :=
        mul_le_mul_of_nonneg_left (finite_to_infinite_window G P ρ δ hδ hδ1 N h).1 he.le
  change c * A * (1 - (N : ℝ) * (1 - evidenceReal G P u / e)) ≤
    G.normalizedValue P ρ δ h
  have he' : 0 < e := he
  apply le_of_mul_le_mul_left _ he'
  calc
    e * (c * A * (1 - (N : ℝ) * (1 - evidenceReal G P u / e))) =
        c * A * (e - (N : ℝ) * (e - evidenceReal G P u)) := by
          field_simp [he'.ne']
    _ ≤ _ := hscaled

end Aux_n8_uniform_deviation_without_randomizing_history

lemma n8_uniform_deviation_without_randomizing_history : ∀ (m n : ℕ) [NeZero m] [NeZero n]
    (Index : Type) (P : FiniteSemimeasurePrior m n Index),
    CoversComputablePureOpponents P →
    PreprocessorSelfDominating P →
    ∀ G : RewardableZeroCounterGame m n,
      ∃ δ₁ : ℝ, δ₁ < 1 ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ δ : ℝ, δ₁ ≤ δ → δ < 1 →
          ∀ π : Policy (Fin m) (Fin n), π.Computable →
            ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
              ρ.Computable ∧
              0 < π.historyMass h ∧ 0 < G.evidence P h ∧
              G.normalizedValue P π δ h + 2 * ε ≤ G.normalizedValue P ρ δ h := by
  classical
  intro m n _ _ Index P hcover hdom G
  obtain ⟨μ, v, γ, hμ0, hμ1, hμ, hv0, hv, hγ0, hγ1, hγ⟩ := finite_game_floors G
  obtain ⟨cWrap, emb, hcWrap, hinj, hw⟩ :=
    hdom finiteMarkerCut finiteMarkerCut_computable
  let lam : ℝ := min 1 cWrap
  have hwrap (i : Index) : ENNReal.ofReal lam * P.weight i ≤ P.weight (emb i) ∧
      P.kernel (emb i) = wrapKernel finiteMarkerCut (P.kernel i) :=
    ⟨(mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_right _ _)) le_rfl).trans (hw i).1, (hw i).2⟩
  let d : ℝ := μ / 8
  let τ : ℝ := lam * μ / 16
  let a : ℝ := d * τ * γ / 128
  let p₀ : ℝ := 1 / (2 * (m : ℝ))
  let ε : ℝ := min a (p₀ * τ) / 2
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hlam : 0 < lam := lt_min (by norm_num) hcWrap
  have hlam1 : lam ≤ 1 := min_le_left _ _
  have hd : 0 < d := by positivity
  have hd8 : d ≤ 1 / 8 := by dsimp [d]; linarith
  have hτ : 0 < τ := by positivity
  have hτμ : τ ≤ μ / 16 := by
    exact div_le_div_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_right hlam1 hμ0.le) (by norm_num)
  have hτ16 : τ ≤ 1 / 16 := by linarith
  have hprod : d * τ * γ / 128 = a := rfl
  have ha0 : 0 < a := by rw [← hprod]; positivity
  have haτ : a ≤ τ / 1024 := by
    rw [← hprod]
    have h₁ := mul_le_mul_of_nonneg_right hd8 hτ.le
    have h₂ := mul_le_mul_of_nonneg_left hγ1 (show 0 ≤ d * τ by positivity)
    linarith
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
  refine ⟨d, by linarith, ε / 2, by positivity, ?_⟩
  intro δ hδd hδ1 π hπ
  have hδ : 0 ≤ δ := hd.le.trans hδd
  suffices ∃ h ρ, ρ.Computable ∧ 0 < π.historyMass h ∧ 0 < G.evidence P h ∧
      G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h by
    obtain ⟨h, ρ, hρ, hπh, hPh, hgain⟩ := this
    exact ⟨h, ρ, hρ, hπh, hPh, by linarith⟩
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
    Aux_n8_uniform_deviation_without_randomizing_history.marker_floor P hcover
      G π select moveSelect hmoveComp hmoveAt
  have reachable (w : History (Fin m) (Fin n)) (hw : MarkerTree G π select move w) :
      0 < π.historyMass w ∧ 0 < G.evidence P w := by
    refine ⟨(marker_tree_invariants G π select move hmoveAt w hw).1, ?_⟩
    have he := hc.trans_le (hcTree w hw)
    change 0 < (G.evidence P w).toReal at he
    exact (ENNReal.toReal_pos_iff.mp he).1
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hδ1
  -- Tighten the evidence ratio with the horizon so repeated-column mass stays large.
  let accuracy := min a (1 / (2 * ((N : ℝ) + 1)))
  have hacc : 0 < accuracy := lt_min ha0 (by positivity)
  have hacca : accuracy ≤ a := min_le_left _ _
  obtain ⟨h, j, hh, hj, hlen, hratio', htail'⟩ :=
    tree_late_marker G P π select move c accuracy δ hc hacc hδ hδ1
      (fun w _ => hselectPos w) hcTree (hnear accuracy hacc)
  have hratio : 1 - a < c / evidenceReal G P h := by linarith
  have htail : δ ^ j < a := htail'.trans_le hacca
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
  by_cases hdetected : ∃ u, MarkerTree G π select move u ∧ safe <+: u ∧
      u.length ≤ j ^ 2 + j ∧ detect u.encode = true
  · obtain ⟨u, hu, hgain⟩ :=
      detected_mixture_loss G P π select base detect bestAct bestOpp cert h j c v γ τ a (4 * a) δ d
        hd hδd hδ1 ha0 ha16 hγ0 haγ rfl hprod hv0 hbase hdet hbestPos hrew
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
    have hlower := Aux_n8_uniform_deviation_without_randomizing_history.wrapped_marker_bound
      G P lam hlam emb hinj hwrap h hclean hmarker s rStar (move h) μ hμ0
      (by rwa [hmove]) δ hδ hδ1 N he
    change lam * ((1 - δ ^ N) * μ) *
      (1 - (N : ℝ) * (1 - evidenceReal G P safe / evidenceReal G P h)) ≤
      G.normalizedValue P C δ h at hlower
    have hsafeRatio : 1 - accuracy < evidenceReal G P safe / evidenceReal G P h :=
      hratio'.trans_le (div_le_div_of_nonneg_right (hcTree safe hsafe) he.le)
    have haccN : (N : ℝ) * accuracy ≤ 1 / 2 := by
      have hh' := (le_div_iff₀ (by positivity : 0 < 2 * ((N : ℝ) + 1))).mp
        (min_le_right a (1 / (2 * ((N : ℝ) + 1))))
      change accuracy * (2 * ((N : ℝ) + 1)) ≤ 1 at hh'
      linarith
    have hmult := mul_le_mul_of_nonneg_left
      (show 1 - evidenceReal G P safe / evidenceReal G P h ≤ accuracy by linarith)
      (Nat.cast_nonneg (α := ℝ) N)
    have hratioHalf : (1 / 2 : ℝ) ≤
        1 - (N : ℝ) * (1 - evidenceReal G P safe / evidenceReal G P h) := by
      linarith
    have hquarter : lam * μ / 4 ≤ G.normalizedValue P C δ h := by
      calc
        _ = (lam * ((1 / 2 : ℝ) * μ)) * (1 / 2) := by ring
        _ ≤ _ := (mul_le_mul
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - δ ^ N by linarith)
              hμ0.le) hlam.le)
          hratioHalf (by norm_num)
          (mul_nonneg hlam.le (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hδ hδ1.le))
            hμ0.le))).trans hlower
    dsimp only [τ] at hτ haτ hupper ⊢
    linarith

lemma n6_randomized_history_deviation : ∀ (m n : ℕ) [NeZero m] [NeZero n]
    (Index : Type) (P : FiniteSemimeasurePrior m n Index),
    CoversComputablePureOpponents P →
    PreprocessorSelfDominating P →
    ∀ G : RewardableZeroCounterGame m n,
      ∃ δ₁ : ℝ, δ₁ < 1 ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ δ : ℝ, δ₁ ≤ δ → δ < 1 →
          ∀ π : Policy (Fin m) (Fin n), π.Computable →
            ∀ h₀ : History (Fin m) (Fin n),
              π.historyMass h₀ ≠ 0 → π.historyMass h₀ ≠ 1 →
              ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
                ρ.Computable ∧
                0 < π.historyMass h ∧ 0 < G.evidence P h ∧
                G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h :=
  by
  intro m n _ _ Index P hC hS G
  obtain ⟨δ₁, hδ₁, ε, hε, H⟩ := n8_uniform_deviation_without_randomizing_history m n Index P hC hS G
  refine ⟨δ₁, hδ₁, ε, hε, ?_⟩
  intro δ hδ hδ1 π hπ h₀ _ _
  obtain ⟨h, ρ, hρ, hm, he, hv⟩ := H δ hδ hδ1 π hπ
  exact ⟨h, ρ, hρ, hm, he, by linarith⟩

lemma task1b2_near_one_nondeterministic : ∀ (m n : ℕ) [NeZero m] [NeZero n]
    (Index : Type) (P : FiniteSemimeasurePrior m n Index),
    CoversComputablePureOpponents P →
    PreprocessorSelfDominating P →
    ∀ G : RewardableZeroCounterGame m n,
      ∃ δ₁ : ℝ, δ₁ < 1 ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ δ : ℝ, δ₁ ≤ δ → δ < 1 →
          ∀ π : Policy (Fin m) (Fin n), π.Computable →
            ¬ (∀ h : History (Fin m) (Fin n), π.historyMass h = 0 ∨ π.historyMass h = 1) →
            ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
              ρ.Computable ∧
              0 < π.historyMass h ∧ 0 < G.evidence P h ∧
              G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h :=
  by
  intro m n _ _ Index P hcov hpsd G
  obtain ⟨δ₁, hδ₁, ε, hε, hA⟩ := n6_randomized_history_deviation m n Index P hcov hpsd G
  refine ⟨δ₁, hδ₁, ε, hε, ?_⟩
  intro δ hδ1 hδ2 π hπ hnd
  obtain ⟨h₀, h0, h1⟩ := n6_nondet_witness π hnd
  exact hA δ hδ1 hδ2 π hπ h₀ h0 h1

lemma task1b2_large_discount_near_one : ∀ (m n : ℕ) [NeZero m] [NeZero n]
    (Index : Type) (P : FiniteSemimeasurePrior m n Index),
    CoversComputablePureOpponents P →
    PreprocessorSelfDominating P →
    ∀ G : RewardableZeroCounterGame m n,
      ∃ δ₁ : ℝ, δ₁ < 1 ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ δ : ℝ, δ₁ ≤ δ → δ < 1 →
          ∀ π : Policy (Fin m) (Fin n), π.Computable →
            ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
              ρ.Computable ∧
              0 < π.historyMass h ∧ 0 < G.evidence P h ∧
              G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h :=
  by
  intro m n _ _ Index P hC hS G
  obtain ⟨δa, hδa, εa, hεa, hA⟩ := task1b2_near_one_deterministic m n Index P hC hS G
  obtain ⟨δb, hδb, εb, hεb, hB⟩ := task1b2_near_one_nondeterministic m n Index P hC hS G
  refine ⟨max δa δb, max_lt hδa hδb, min εa εb, lt_min hεa hεb, ?_⟩
  intro δ hδ hδ1 π hπ
  by_cases hd : ∀ h : History (Fin m) (Fin n), π.historyMass h = 0 ∨ π.historyMass h = 1
  · obtain ⟨h, ρ, hρ, h1, h2, h3⟩ := hA δ (le_trans (le_max_left _ _) hδ) hδ1 π hπ hd
    exact ⟨h, ρ, hρ, h1, h2, by linarith [min_le_left εa εb]⟩
  · obtain ⟨h, ρ, hρ, h1, h2, h3⟩ := hB δ (le_trans (le_max_right _ _) hδ) hδ1 π hπ hd
    exact ⟨h, ρ, hρ, h1, h2, by linarith [min_le_right εa εb]⟩

namespace Aux_task1b2_large_discount_bounded

open Filter Topology

variable {m n : ℕ} [NeZero m] [NeZero n]

private lemma exists_selector (π : Policy (Fin m) (Fin n)) (hπ : π.Computable) :
    ∃ select : Enc m n → Fin m, _root_.Computable select ∧
      ∀ h : History (Fin m) (Fin n), 1 / (2 * (m : ℝ)) ≤ (π h (select h.encode)).toReal := by
  classical
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  let e : ℝ := 1 / (4 * m)
  obtain ⟨M, hM, pHat, hcomp, herr⟩ :=
    exists_bucket_approx π hπ e (by dsimp [e]; positivity)
  have hmax (x : Fin m → Fin (M + 1)) :
      ∃ a : Fin m, ∀ b : Fin m, x b ≤ x a := Finite.exists_max x
  choose pick hpick using hmax
  refine ⟨pick ∘ pHat, (Primrec.dom_finite pick).to_comp.comp hcomp, ?_⟩
  intro h
  obtain ⟨a, ha⟩ := Finite.exists_max (fun r : Fin m => (π h r).toReal)
  have hmass : 1 / (m : ℝ) ≤ (π h a).toReal := by
    apply (div_le_iff₀ hm).2
    calc
      1 = ∑ r : Fin m, (π h r).toReal := (finite_policy_toReal_sum π h).symm
      _ ≤ ∑ _r : Fin m, (π h a).toReal :=
        Finset.sum_le_sum fun r _ => ha r
      _ = (π h a).toReal * m := by simp [mul_comm]
  have hgrid : ((pHat h.encode a : ℕ) : ℝ) / M ≤
      ((pHat h.encode (pick (pHat h.encode)) : ℕ) : ℝ) / M := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hpick (pHat h.encode) a
  change 1 / (2 * (m : ℝ)) ≤ (π h (pick (pHat h.encode))).toReal
  have he : 1 / (m : ℝ) = 4 * e := by dsimp [e]; ring
  have he' : 1 / (2 * (m : ℝ)) = 2 * e := by dsimp [e]; ring
  linarith only [hmass, hgrid, (abs_le.mp (herr h a)).1,
    (abs_le.mp (herr h (pick (pHat h.encode)))).2, he, he']

private lemma forced_value (G : RewardableZeroCounterGame m n)
    {Index : Type} (P : FiniteSemimeasurePrior m n Index) (π : Policy (Fin m) (Fin n))
    (δ : ℝ) (hd : 0 ≤ δ) (hd₁ : δ < 1) (h : History (Fin m) (Fin n)) (a : Fin m) :
    G.normalizedValue P (ChronologicalPrior.forceAction π h a) δ h =
      ∑ b : Fin n, G.predictReal P h b *
        ((1 - δ) * (G.payoff a b : ℝ) + δ * G.normalizedValue P π δ (finiteChild G h a b)) := by
  classical
  let σ := ChronologicalPrior.forceAction π h a
  have hcontinuation (N : ℕ) (u : History (Fin m) (Fin n)) (hu : h.length < u.length) :
      G.finiteValue P σ δ N u = G.finiteValue P π δ N u := by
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
  let F (ρ : Policy (Fin m) (Fin n)) (u : History (Fin m) (Fin n)) (N : ℕ) :=
    (1 - δ) * G.finiteValue P ρ δ N u
  have hlim (ρ : Policy (Fin m) (Fin n)) (u : History (Fin m) (Fin n)) :
      Tendsto (F ρ u) atTop (𝓝 (G.normalizedValue P ρ δ u)) := by
    have hlower : Tendsto (fun N : ℕ => G.normalizedValue P ρ δ u - δ ^ N)
        atTop (𝓝 (G.normalizedValue P ρ δ u)) := by
      simpa only [sub_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd₁).const_sub (G.normalizedValue P ρ δ u)
    exact hlower.squeeze tendsto_const_nhds
      (fun N => sub_le_iff_le_add.mpr (finite_to_infinite_window G P ρ δ hd hd₁ N u).2)
      (fun N => (finite_to_infinite_window G P ρ δ hd hd₁ N u).1)
  have hforced (N : ℕ) : F σ h (N + 1) =
      ∑ b : Fin n, G.predictReal P h b *
        ((1 - δ) * (G.payoff a b : ℝ) + δ * F π (finiteChild G h a b) N) := by
    have hhere : σ h = PMF.pure a := by simp [σ, ChronologicalPrior.forceAction]
    dsimp only [F]
    rw [RewardableZeroCounterGame.finiteValue, hhere, Finset.sum_eq_single a]
    · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hcontinuation N _ (by simp)]
      unfold finiteChild
      ring
    · intro r _ hne
      rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero, zero_mul]
    · simp
  have hsum : Tendsto (fun N => ∑ b : Fin n, G.predictReal P h b *
      ((1 - δ) * (G.payoff a b : ℝ) + δ * F π (finiteChild G h a b) N)) atTop
      (𝓝 (∑ b : Fin n, G.predictReal P h b *
        ((1 - δ) * (G.payoff a b : ℝ) + δ * G.normalizedValue P π δ (finiteChild G h a b)))) :=
    tendsto_finsetSum _ fun b _ =>
      tendsto_const_nhds.mul (tendsto_const_nhds.add
        (tendsto_const_nhds.mul (hlim π (finiteChild G h a b))))
  simp_rw [← hforced] at hsum
  exact tendsto_nhds_unique ((hlim σ h).comp (tendsto_add_atTop_nat 1)) hsum

/-- A positive evidence floor yields a tail with uniformly small one-step losses. -/
private lemma stable_tail (E : ℕ → ℝ) (w η : ℝ) (hw : 0 < w) (hη : 0 < η)
    (hf : ∀ t, w ≤ E t) (hm : ∀ t, E (t + 1) ≤ E t) :
    ∃ T : ℕ, ∀ t ≥ T, (1 - η) * E t < E (t + 1) := by
  have hb : BddBelow (Set.range E) := ⟨w, by rintro _ ⟨t, rfl⟩; exact hf t⟩
  let L := sInf (Set.range E)
  have hL : 0 < L := hw.trans_le (le_csInf (Set.range_nonempty E) (by
    rintro _ ⟨t, rfl⟩
    exact hf t))
  have hl (t : ℕ) : L ≤ E t := csInf_le hb ⟨t, rfl⟩
  obtain ⟨_, ⟨T, rfl⟩, hT⟩ := exists_lt_of_csInf_lt (Set.range_nonempty E)
    (show L < L + η * L by linarith only [mul_pos hη hL])
  refine ⟨T, fun t ht => ?_⟩
  have hte := (antitone_nat_of_succ_le hm) ht
  have hp := mul_le_mul_of_nonneg_left (hl t) hη.le
  linarith only [hte, hp, hT, hl (t + 1)]

end Aux_task1b2_large_discount_bounded

lemma task1b2_large_discount_bounded : ∀ (m n : ℕ) [NeZero m] [NeZero n]
    (Index : Type) (P : FiniteSemimeasurePrior m n Index),
    CoversComputablePureOpponents P →
    PreprocessorSelfDominating P →
    ∀ G : RewardableZeroCounterGame m n,
      ∀ δ₀ δ₁ : ℝ, 0 < δ₀ → δ₁ < 1 →
        ∃ ε : ℝ, 0 < ε ∧
          ∀ δ : ℝ, δ₀ ≤ δ → δ ≤ δ₁ →
            ∀ π : Policy (Fin m) (Fin n), π.Computable →
              ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
                ρ.Computable ∧
                0 < π.historyMass h ∧ 0 < G.evidence P h ∧
                G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h := by
  classical
  intro m n _ _ Index P hcover _ G δ₀ δ₁ hδ₀ hδ₁_lt
  choose best hbest using G.counter_best_pos
  obtain ⟨worst, hworst⟩ :=
    Finite.exists_min (fun a : Fin m => (G.payoff (best a) (G.counterMove a) : ℝ))
  let reward : ℝ := G.payoff (best worst) (G.counterMove worst)
  have hreward : 0 < reward := by
    dsimp only [reward]
    exact_mod_cast hbest worst
  let upper := max δ₁ (1 / 2)
  have hupper₁ : upper < 1 := max_lt hδ₁_lt (by norm_num)
  have hfactor : 0 < 1 - upper := sub_pos.mpr hupper₁
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  let c : ℝ := 1 / (2 * m)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith only [hm₁])
  let θ := (1 - upper) * reward / 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let gap := (1 - upper) * (θ / 2)
  have hgap : 0 < gap := by dsimp [gap]; positivity
  have hgapθ : gap ≤ θ / 2 :=
    mul_le_of_le_one_left (by positivity) (by
      have hh : (1 / 2 : ℝ) ≤ upper := le_max_right _ _
      linarith)
  let η : ℝ := min (1 / 2) (gap / 4)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηhalf : η ≤ 1 / 2 := min_le_left _ _
  have hηgap : η ≤ gap / 4 := min_le_right _ _
  let ε := c * η
  have hε : 0 < ε := mul_pos hc hη
  have hεθ : ε ≤ θ / 2 :=
    (mul_le_of_le_one_left hη.le hc₁).trans (by linarith only [hηgap, hgapθ, hθ])
  refine ⟨ε, hε, ?_⟩
  intro δ hδlow hδhigh π hπ
  have hδ : 0 ≤ δ := hδ₀.le.trans hδlow
  have hδupper : δ ≤ upper := hδhigh.trans (le_max_left _ _)
  have hδ₁ : δ < 1 := hδupper.trans_lt hupper₁
  obtain ⟨select, hselect, hmass⟩ := Aux_task1b2_large_discount_bounded.exists_selector π hπ
  let move := G.counterMove ∘ select
  obtain ⟨i, hi, hkernel⟩ := hcover move ((Primrec.dom_finite G.counterMove).to_comp.comp hselect)
  let path : ℕ → History (Fin m) (Fin n) :=
    Nat.rec [] (fun _ u => finiteChild G u (select u.encode) (move u.encode))
  let a (t : ℕ) := select (path t).encode
  let b (t : ℕ) := move (path t).encode
  have hstep (t : ℕ) : path (t + 1) = finiteChild G (path t) (a t) (b t) := rfl
  have hzero (t : ℕ) : G.payoff (a t) (b t) = 0 := G.counter_zero (a t)
  have hreach (t : ℕ) : 0 < π.historyMass (path t) := by
    induction t with
    | zero => simp [path, Policy.historyMass]
    | succ t ih =>
      have hat : 0 < π (path t) (a t) :=
        ENNReal.toReal_pos_iff.mp (hc.trans_le (hmass (path t))) |>.1
      simpa only [hstep, finiteChild, Policy.historyMass, List.reverseRecOn_concat] using
        (pos_iff_ne_zero.mpr (mul_ne_zero (ne_of_gt ih) (ne_of_gt hat)))
  have hpure (t : ℕ) : G.historyMass (P.kernel i) (path t) = 1 := by
    induction t with
    | zero => simp [path, RewardableZeroCounterGame.historyMass]
    | succ t ih =>
      rw [hstep, finiteChild, RewardableZeroCounterGame.historyMass, List.reverseRecOn_concat]
      change G.historyMass (P.kernel i) (path t) *
        (if G.payoff (a t) (b t) = G.payoff (a t) (b t)
          then (P.kernel i).moveMass (path t) (b t) else 0) = 1
      rw [ih, hkernel]
      simp [ofPureOpponent, b]
  have hfloor (t : ℕ) : P.weight i ≤ G.evidence P (path t) := by
    calc
      P.weight i = P.weight i * G.historyMass (P.kernel i) (path t) := by rw [hpure, mul_one]
      _ ≤ G.evidence P (path t) :=
        le_tsum (fun j => P.weight j * G.historyMass (P.kernel j) (path t)) i
  let E (t : ℕ) := evidenceReal G P (path t)
  have htop (t : ℕ) : G.evidence P (path t) ≠ ⊤ :=
    ((finite_evidence_le_one G P _).trans_lt ENNReal.one_lt_top).ne
  have hw : 0 < (P.weight i).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨hi, (hfloor 0).trans_lt (lt_top_iff_ne_top.mpr (htop 0))⟩
  have hf (t : ℕ) : (P.weight i).toReal ≤ E t := ENNReal.toReal_mono (htop t) (hfloor t)
  have hpredict (t : ℕ) : E t * G.predictReal P (path t) (b t) = E (t + 1) := by
    simpa only [E, hstep] using (finite_evidence_step G P (path t) (a t)).1 (b t)
  have hmono (t : ℕ) : E (t + 1) ≤ E t := by
    rw [← hpredict]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg
      ((Finset.single_le_sum (f := G.predictReal P (path t))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (b t))).trans
        (finite_predictReal_sum_le G P (path t)))
  obtain ⟨T, htail⟩ :=
    Aux_task1b2_large_discount_bounded.stable_tail E _ η hw hη hf hmono
  have hgood (t : ℕ) (ht : T ≤ t) : 1 - η < G.predictReal P (path t) (b t) := by
    have hh := htail t ht
    rw [← hpredict, mul_comm (1 - η)] at hh
    exact lt_of_mul_lt_mul_left hh (hw.trans_le (hf t)).le
  by_contra hn
  push Not at hn
  let V (t : ℕ) := G.normalizedValue P π δ (path t)
  have hbounds (u : History (Fin m) (Fin n)) :
      0 ≤ G.normalizedValue P π δ u ∧ G.normalizedValue P π δ u ≤ 1 := by
    simpa [RewardableZeroCounterGame.finiteValue] using
      finite_to_infinite_window G P π δ hδ hδ₁ 0 u
  have hdev (t : ℕ) (r : Fin m) :
      G.normalizedValue P (ChronologicalPrior.forceAction π (path t) r) δ (path t) ≤
        V t + ε :=
    hn (path t) _ (ChronologicalPrior.forceAction_computable π hπ (path t) r)
      (hreach t) (hi.trans_le (hfloor t))
  have hV (t : ℕ) (ht : T ≤ t) : θ / 2 ≤ V t := by
    let u := path t
    let r := best (a t)
    let p (s : Fin n) := G.predictReal P u s
    let Q (s : Fin n) := (1 - δ) * (G.payoff r s : ℝ) +
      δ * G.normalizedValue P π δ (finiteChild G u r s)
    have hrow : reward ≤ (G.payoff r (b t) : ℝ) := hworst (a t)
    have hpayoff (s : Fin n) : 0 ≤ (G.payoff r s : ℝ) := by
      exact_mod_cast G.payoff_nonneg r s
    have hQ (s : Fin n) : 0 ≤ Q s :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hδ₁.le) (hpayoff s))
        (mul_nonneg hδ (hbounds _).1)
    have hbestQ : (1 - upper) * reward ≤ Q (b t) := calc
      _ ≤ (1 - δ) * reward :=
        mul_le_mul_of_nonneg_right (by linarith only [hδupper]) hreward.le
      _ ≤ (1 - δ) * (G.payoff r (b t) : ℝ) :=
        mul_le_mul_of_nonneg_left hrow (sub_nonneg.mpr hδ₁.le)
      _ ≤ Q (b t) := le_add_of_nonneg_right (mul_nonneg hδ (hbounds _).1)
    have hp : (1 / 2 : ℝ) ≤ p (b t) := by
      have hgood' := hgood t ht
      change 1 - η < p (b t) at hgood'
      linarith only [hgood', hηhalf]
    have hgain : θ ≤ G.normalizedValue P (ChronologicalPrior.forceAction π u r) δ u := calc
      θ = (1 / 2) * ((1 - upper) * reward) := by dsimp [θ]; ring
      _ ≤ p (b t) * Q (b t) :=
        mul_le_mul hp hbestQ (mul_nonneg hfactor.le hreward.le)
          ENNReal.toReal_nonneg
      _ ≤ ∑ s : Fin n, p s * Q s :=
        Finset.single_le_sum (fun s _ => mul_nonneg ENNReal.toReal_nonneg (hQ s))
          (Finset.mem_univ (b t))
      _ = _ := (Aux_task1b2_large_discount_bounded.forced_value G P π δ hδ hδ₁ u r).symm
    have hh := hdev t r
    change G.normalizedValue P (ChronologicalPrior.forceAction π u r) δ u ≤ V t + ε at hh
    linarith only [hgain, hh, hεθ]
  have hgrow (t : ℕ) (ht : T ≤ t) : V t + η ≤ V (t + 1) := by
    let u := path t
    let F (r : Fin m) := G.normalizedValue P (ChronologicalPrior.forceAction π u r) δ u
    let μ (r : Fin m) := (π u r).toReal
    have hF (r : Fin m) : F r ≤ V t + ε :=
      hdev t r
    have hdiff : μ (a t) * (V t + ε - F (a t)) ≤ ε := by
      calc
        _ ≤ ∑ r : Fin m, μ r * (V t + ε - F r) :=
          Finset.single_le_sum (fun r _ => mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hF r)))
            (Finset.mem_univ (a t))
        _ = ε := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
          change (∑ r : Fin m, (π u r).toReal) * (V t + ε) -
            (∑ r : Fin m, (π u r).toReal * F r) = ε
          rw [finite_policy_toReal_sum, ← normalized_first_action G P π u δ hδ hδ₁]
          change 1 * (V t + ε) - V t = ε
          ring
    have hloss : V t - F (a t) ≤ gap / 4 := by
      by_contra! hh
      have hlt : c * (gap / 4) < μ (a t) * (V t + ε - F (a t)) := calc
        _ ≤ μ (a t) * (gap / 4) :=
          mul_le_mul_of_nonneg_right (hmass u) (by positivity)
        _ < _ := mul_lt_mul_of_pos_left (by linarith only [hh, hε]) (hc.trans_le (hmass u))
      have he : ε ≤ c * (gap / 4) := mul_le_mul_of_nonneg_left hηgap hc.le
      exact (not_lt_of_ge (hdiff.trans he)) hlt
    let p (s : Fin n) := G.predictReal P u s
    let Q (s : Fin n) := (1 - δ) * (G.payoff (a t) s : ℝ) +
      δ * G.normalizedValue P π δ (finiteChild G u (a t) s)
    have hQ (s : Fin n) : Q s ≤ 1 := by
      have hp : (G.payoff (a t) s : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one (a t) s
      have hp' := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hδ₁.le)
      have hv := mul_le_mul_of_nonneg_left (hbounds (finiteChild G u (a t) s)).2 hδ
      dsimp [Q]
      linarith only [hp', hv]
    have hQb : Q (b t) = δ * V (t + 1) := by
      dsimp only [Q, V, u]
      rw [hzero, Rat.cast_zero, mul_zero, zero_add, hstep]
    have hforce : F (a t) ≤ δ * V (t + 1) + η := by
      rw [show F (a t) = ∑ s : Fin n, p s * Q s from
        Aux_task1b2_large_discount_bounded.forced_value G P π δ hδ hδ₁ u (a t)]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (b t)), hQb]
      have hpSum : (∑ s ∈ Finset.univ.erase (b t), p s) + p (b t) ≤ 1 :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ (b t))).trans_le
          (finite_predictReal_sum_le G P u)
      have hpb : p (b t) ≤ 1 := by
        have hnn : 0 ≤ ∑ s ∈ Finset.univ.erase (b t), p s :=
          Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        linarith only [hpSum, hnn]
      have hother : (∑ s ∈ Finset.univ.erase (b t), p s * Q s) ≤
          ∑ s ∈ Finset.univ.erase (b t), p s :=
        Finset.sum_le_sum fun s _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (hQ s)
      have hchosen := mul_le_of_le_one_left (mul_nonneg hδ (hbounds (path (t + 1))).1) hpb
      have hgood' : 1 - η < p (b t) := hgood t ht
      linarith only [hother, hchosen, hpSum, hgood']
    have hdiscount : gap ≤ (1 - δ) * V (t + 1) := calc
      _ ≤ (1 - upper) * V (t + 1) :=
        mul_le_mul_of_nonneg_left (hV (t + 1) (ht.trans (Nat.le_succ t))) hfactor.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hδupper]) (hbounds _).1
    linarith only [hloss, hforce, hdiscount, hηgap, hgap]
  have hlinear (k : ℕ) : V T + (k : ℝ) * η ≤ V (T + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hgrow (T + k) (Nat.le_add_right T k)
      rw [Nat.cast_succ, Nat.add_succ]
      linarith only [ih, hh]
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / η)
  have hk' : 1 < (k : ℝ) * η := (div_lt_iff₀ hη).mp hk
  linarith only [hlinear k, hk', (hbounds (path T)).1, (hbounds (path (T + k))).2]

theorem task1b2_large_discount : ∀ (m n : ℕ) [NeZero m] [NeZero n]
    (Index : Type) (P : FiniteSemimeasurePrior m n Index),
    CoversComputablePureOpponents P →
    PreprocessorSelfDominating P →
    ∀ G : RewardableZeroCounterGame m n,
      ∀ δ₀ : ℝ, 0 < δ₀ →
        ∃ ε : ℝ, 0 < ε ∧
          ∀ δ : ℝ, δ₀ ≤ δ → δ < 1 →
            ∀ π : Policy (Fin m) (Fin n), π.Computable →
              ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
                ρ.Computable ∧
                0 < π.historyMass h ∧ 0 < G.evidence P h ∧
                G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h :=
  by
  intro m n inst1 inst2 Index P hC hS G δ₀ hδ₀
  obtain ⟨δ₁, hδ₁, ε₁, hε₁, h₁⟩ := task1b2_large_discount_near_one m n Index P hC hS G
  obtain ⟨ε₂, hε₂, h₂⟩ := task1b2_large_discount_bounded m n Index P hC hS G δ₀ δ₁ hδ₀ hδ₁
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro δ hδ0 hδ1 π hπ
  by_cases hd : δ₁ ≤ δ
  · obtain ⟨h, ρ, hρ, hm, he, hv⟩ := h₁ δ hd hδ1 π hπ
    exact ⟨h, ρ, hρ, hm, he, by linarith [min_le_left ε₁ ε₂]⟩
  · obtain ⟨h, ρ, hρ, hm, he, hv⟩ := h₂ δ hδ0 (le_of_lt (not_le.mp hd)) π hπ
    exact ⟨h, ρ, hρ, hm, he, by linarith [min_le_right ε₁ ε₂]⟩

theorem target : Task1b2Statement :=
  by
  unfold Task1b2Statement
  intro m n _ _ Index P hC hS G
  obtain ⟨ε₁, hε₁, δ₀, hδ₀, h₁⟩ := task1b2_small_discount m n Index P hC hS G
  obtain ⟨ε₂, hε₂, h₂⟩ := task1b2_large_discount m n Index P hC hS G δ₀ hδ₀
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro δ hδ0 hδ1 π hπ
  by_cases hδ : δ < δ₀
  · obtain ⟨h, ρ, hρ, hm, he, hv⟩ := h₁ δ hδ0 hδ π hπ
    refine ⟨h, ρ, hρ, hm, he, ?_⟩
    have hmin : min ε₁ ε₂ ≤ ε₁ := min_le_left ε₁ ε₂
    linarith
  · obtain ⟨h, ρ, hρ, hm, he, hv⟩ := h₂ δ (not_lt.mp hδ) hδ1 π hπ
    refine ⟨h, ρ, hρ, hm, he, ?_⟩
    have hmin : min ε₁ ε₂ ≤ ε₂ := min_le_right ε₁ ε₂
    linarith

end GrainOfTruth.Games.Task1b2
