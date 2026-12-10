/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Library.GrainOfTruth.Core.Model
public import Mathlib.Computability.Partrec

/-! # Uniform rational approximation of normalized policies -/

@[expose] public section

namespace GrainOfTruth

/-- A signed numerator and the predecessor of a positive denominator. -/
abbrev RationalCode := ℤ × ℕ

/-- Interpret the code as a rational number. -/
def RationalCode.value (code : RationalCode) : ℚ :=
  (code.1 : ℚ) / (code.2.succ : ℚ)

/-- Encode a rational using its reduced numerator and positive denominator. -/
def RationalCode.encode (q : ℚ) : RationalCode :=
  (q.num, q.den.pred)

@[simp] theorem RationalCode.value_encode (q : ℚ) : (RationalCode.encode q).value = q := by
  change (q.num : ℚ) / (q.den.pred.succ : ℚ) = q
  rw [Nat.succ_pred_eq_of_pos q.den_pos]
  exact Rat.num_div_den q

/-- A history with each rational reward replaced by its numerator and denominator code. -/
abbrev EncodedHistory (Action Observation : Type*) :=
  List (Action × Observation × RationalCode)

/-- Encode each completed round in chronological order. -/
def History.encode {Action Observation : Type*} (history : History Action Observation) :
    EncodedHistory Action Observation :=
  history.map fun (action, percept) =>
    (action, percept.observation, RationalCode.encode percept.reward)

/-- A single total recursive function approximates all action probabilities to error
at most (2^{-n}), where (n) is the precision input. -/
def Policy.Computable {Action Observation : Type*} [Primcodable Action] [Primcodable Observation]
    (policy : Policy Action Observation) : Prop :=
  ∃ approx : EncodedHistory Action Observation × Action × ℕ → RationalCode,
    _root_.Computable approx ∧
      ∀ history action n,
        |((approx (History.encode history, action, n)).value : ℝ) -
          (policy history action).toReal| ≤ (1 : ℝ) / 2 ^ n

/-- A computable selector on encoded histories induces a computable point-mass policy. -/
theorem Policy.computable_pure {Action Observation : Type*}
    [Primcodable Action] [Primcodable Observation]
    (select : EncodedHistory Action Observation → Action) (hSelect : _root_.Computable select) :
    Policy.Computable (fun history => PMF.pure (select (History.encode history))) := by
  classical
  let approx : EncodedHistory Action Observation × Action × ℕ → RationalCode :=
    fun input => if input.2.1 = select input.1 then (1, 0) else (0, 0)
  have hEq : _root_.Computable (fun input : EncodedHistory Action Observation × Action × ℕ =>
      decide (input.2.1 = select input.1)) :=
    (Primrec₂.to_comp Primrec.eq.decide).comp (Computable.fst.comp Computable.snd)
      (hSelect.comp Computable.fst)
  refine ⟨approx, ?_, ?_⟩
  · exact (Primrec.cond Primrec.id (Primrec.const (1, 0)) (Primrec.const (0, 0))).to_comp.comp
      hEq |>.of_eq (fun input => by simp [approx])
  · intro history action n
    by_cases h : action = select (History.encode history) <;>
      simp [approx, RationalCode.value, h, PMF.pure_apply]

/-- Test a positive rational threshold using the natural code of the signed numerator.
Nonnegative numerators have even codes equal to twice the numerator. -/
private def meetsThreshold (scale : ℕ) (code : RationalCode) : Bool :=
  let numerator := Encodable.encode code.1
  decide (numerator % 2 = 0) &&
    decide (6 * code.2.succ ≤ scale * numerator)

private theorem primrec_meetsThreshold (scale : ℕ) : Primrec (meetsThreshold scale) := by
  have numerator := Primrec.encode.comp (Primrec.fst : Primrec (Prod.fst : RationalCode → ℤ))
  exact Primrec.and.comp
    ((Primrec.eq.comp (Primrec.nat_mod.comp numerator (Primrec.const 2))
      (Primrec.const 0)).decide)
    ((Primrec.nat_le.comp
      (Primrec.nat_mul.comp (Primrec.const 6) (Primrec.succ.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const scale) numerator)).decide)

private theorem meetsThreshold_iff (scale : ℕ) (hs : 0 < scale) (code : RationalCode) :
    meetsThreshold scale code = true ↔ (3 : ℝ) / scale ≤ (code.value : ℝ) := by
  rcases code with ⟨numerator, denominator⟩
  have hd : (0 : ℝ) < (denominator.succ : ℝ) := by positivity
  have hs' : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hs
  rw [RationalCode.value, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_le_div_iff₀ hs' hd]
  cases numerator with
  | ofNat n =>
    change (decide ((2 * n) % 2 = 0) && decide (6 * denominator.succ ≤ scale * (2 * n))) =
      true ↔ (3 : ℝ) * denominator.succ ≤ (n : ℝ) * scale
    simp only [Nat.mul_mod_right, decide_true, Bool.true_and, decide_eq_true_eq]
    have h : (6 * denominator.succ ≤ scale * (2 * n)) ↔
        (6 : ℝ) * denominator.succ ≤ (scale : ℝ) * (2 * n) := by exact_mod_cast Iff.rfl
    rw [h]
    constructor <;> intro H <;> nlinarith
  | negSucc n =>
    have h : (Int.negSucc n : ℝ) ≤ 0 := by exact_mod_cast (show Int.negSucc n ≤ 0 by omega)
    have hneg : ¬ (3 : ℝ) * denominator.succ ≤ (Int.negSucc n : ℝ) * scale :=
      not_le.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h hs'.le) (by positivity))
    change (decide ((2 * n + 1) % 2 = 0) &&
      decide (6 * denominator.succ ≤ scale * (2 * n + 1))) = true ↔ _
    have hodd : ¬ (2 * n + 1) % 2 = 0 := by omega
    simp only [hodd, decide_false, Bool.false_and, Bool.false_eq_true]
    exact ⟨False.elim, hneg⟩

/-- Test whether the rational code represents a value at least one half. -/
@[no_expose] def RationalCode.atLeastHalf (code : RationalCode) : Bool := meetsThreshold 6 code

theorem RationalCode.primrec_atLeastHalf : Primrec RationalCode.atLeastHalf :=
  primrec_meetsThreshold 6

theorem RationalCode.atLeastHalf_iff (code : RationalCode) :
    code.atLeastHalf = true ↔ (1 / 2 : ℝ) ≤ (code.value : ℝ) := by
  have threshold : (3 : ℝ) / (6 : ℕ) = 1 / 2 := by norm_num
  simpa only [RationalCode.atLeastHalf, threshold] using meetsThreshold_iff 6 (by norm_num) code

private theorem computable_select_of_list {Input Action : Type*}
    [Primcodable Input] [Primcodable Action] (test : Input → Action → Bool)
    (htest : ∀ a, _root_.Computable (fun input => test input a))
    (fallback : Action) (actions : List Action) :
    ∃ select : Input → Action, _root_.Computable select ∧
      ∀ input, (∃ a ∈ actions, test input a = true) → test input (select input) = true := by
  induction actions with
  | nil => exact ⟨fun _ => fallback, Computable.const fallback, by simp⟩
  | cons a actions ih =>
    obtain ⟨select, hselect, hgood⟩ := ih
    refine ⟨fun input => bif test input a then a else select input,
      Computable.cond (htest a) (Computable.const a) hselect, ?_⟩
    intro input ⟨candidate, hmem, hpass⟩
    cases htest_a : test input a with
    | true => simp [htest_a]
    | false =>
      simp only [htest_a, Bool.cond_false]
      rcases List.mem_cons.mp hmem with rfl | htail
      · simp [htest_a] at hpass
      · exact hgood input ⟨candidate, htail, hpass⟩

/-- A uniformly computable policy on a finite alphabet admits a computable pure
selector whose chosen action has probability at least half the uniform mass. -/
theorem Policy.Computable.exists_pure_selector {Action Observation : Type*}
    [Fintype Action] [Primcodable Action] [Primcodable Observation]
    {policy : Policy Action Observation} (hpolicy : policy.Computable) :
    ∃ select : EncodedHistory Action Observation → Action, _root_.Computable select ∧
      ∀ history, (1 : ℝ) / (2 * Fintype.card Action) ≤
        (policy history (select (History.encode history))).toReal := by
  classical
  obtain ⟨approx, happrox, herror⟩ := hpolicy
  obtain ⟨fallback, _⟩ := (policy []).support_nonempty
  have : Nonempty Action := ⟨fallback⟩
  let scale := 4 * Fintype.card Action
  have hs : 0 < scale := Nat.mul_pos (by decide) Fintype.card_pos
  have hc : (0 : ℝ) < (Fintype.card Action : ℝ) := by exact_mod_cast Fintype.card_pos
  have hprecision : (1 : ℝ) / 2 ^ scale ≤ 1 / (scale : ℝ) := by
    apply one_div_le_one_div_of_le (by exact_mod_cast hs)
    exact_mod_cast Nat.lt_two_pow_self.le
  let test := fun input action => meetsThreshold scale (approx (input, action, scale))
  have htest (action : Action) : _root_.Computable (fun input => test input action) :=
    (primrec_meetsThreshold scale).to_comp.comp
      (happrox.comp (Computable.id.pair (Computable.const (action, scale))))
  obtain ⟨select, hselect, hgood⟩ :=
    computable_select_of_list test htest fallback Finset.univ.toList
  refine ⟨select, hselect, ?_⟩
  intro history
  have htotal : ∑ a : Action, policy history a = 1 := by
    simpa only [tsum_fintype] using (policy history).tsum_coe
  have hsum : ∑ a : Action, (policy history a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ => (policy history).apply_ne_top a),
      htotal, ENNReal.toReal_one]
  have huniform : (∑ _ : Action, (1 : ℝ) / Fintype.card Action) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hc.ne']
  obtain ⟨action, _, hmass⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty (α := Action)) (huniform.trans hsum.symm).le
  have hscale : (scale : ℝ) = 4 * Fintype.card Action := by
    simp [scale]
  have huniform' : (1 : ℝ) / Fintype.card Action = 4 / (scale : ℝ) := by
    rw [hscale]
    field_simp
  have hhalf : (1 : ℝ) / (2 * Fintype.card Action) = 2 / (scale : ℝ) := by
    rw [hscale]
    field_simp
    norm_num
  have hpass : test (History.encode history) action = true := by
    apply (meetsThreshold_iff scale hs _).2
    have hlower := (abs_le.mp ((herror history action scale).trans hprecision)).1
    rw [huniform'] at hmass
    simp only [div_eq_mul_inv, one_mul] at hlower hmass ⊢
    linarith only [hlower, hmass]
  have hselected := (meetsThreshold_iff scale hs _).1
    (hgood (History.encode history) ⟨action, by simp, hpass⟩)
  have hupper := (abs_le.mp
    ((herror history (select (History.encode history)) scale).trans hprecision)).2
  rw [hhalf]
  simp only [div_eq_mul_inv, one_mul] at hselected hupper ⊢
  linarith only [hselected, hupper]

/-- For a fixed finite nonempty action alphabet, one positive bound works for
all computable policies and all histories. -/
theorem Policy.exists_uniform_purity_bound {Action Observation : Type*}
    [Finite Action] [Nonempty Action] [Primcodable Action] [Primcodable Observation] :
    ∃ ν : ℝ, 0 < ν ∧
      ∀ policy : Policy Action Observation, policy.Computable →
        ∃ select : EncodedHistory Action Observation → Action,
          _root_.Computable select ∧
          Policy.Computable (fun history => PMF.pure (select (History.encode history))) ∧
          ∀ history, ν < (policy history (select (History.encode history))).toReal := by
  let := Fintype.ofFinite Action
  have hc : (0 : ℝ) < (Fintype.card Action : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨1 / (4 * Fintype.card Action), by positivity, ?_⟩
  intro policy hpolicy
  obtain ⟨select, hselect, hmass⟩ := hpolicy.exists_pure_selector
  refine ⟨select, hselect, Policy.computable_pure select hselect, fun history => ?_⟩
  exact (one_div_lt_one_div_of_lt (by positivity) (by linarith)).trans_le (hmass history)

/-- A computable point-mass policy determines a computable selector for its
unique chosen action on each history. -/
theorem Policy.Computable.exists_selector_eq {Action Observation : Type*}
    [Finite Action] [Primcodable Action] [Primcodable Observation]
    {choose : History Action Observation → Action}
    (hpolicy : Policy.Computable (fun history => PMF.pure (choose history))) :
    ∃ select : EncodedHistory Action Observation → Action, _root_.Computable select ∧
      ∀ history, select (History.encode history) = choose history := by
  classical
  let := Fintype.ofFinite Action
  have : Nonempty Action := ⟨choose []⟩
  obtain ⟨select, hselect, hmass⟩ := hpolicy.exists_pure_selector
  refine ⟨select, hselect, fun history => ?_⟩
  by_contra hne
  have hc : (0 : ℝ) < (Fintype.card Action : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos : (0 : ℝ) < 1 / (2 * Fintype.card Action) := by positivity
  have hzero := hmass history
  simp only [PMF.pure_apply, hne, ite_false, ENNReal.toReal_zero] at hzero
  exact (not_le_of_gt hpos) hzero

/-- Translate a computable point-mass policy by a finite action map and a history
map with a computable realization on encoded histories. -/
theorem Policy.computable_pure_translate {A₁ O₁ A₂ O₂ : Type*}
    [Finite A₁] [Primcodable A₁] [Primcodable O₁] [Primcodable A₂] [Primcodable O₂]
    {choose : History A₁ O₁ → A₁}
    (hpolicy : Policy.Computable (fun history => PMF.pure (choose history)))
    (actionMap : A₁ → A₂) (historyMap : History A₂ O₂ → History A₁ O₁)
    (translate : EncodedHistory A₂ O₂ → EncodedHistory A₁ O₁)
    (htranslate : _root_.Computable translate)
    (hencode : ∀ history, translate (History.encode history) = (historyMap history).encode) :
    Policy.Computable (fun history => PMF.pure (actionMap (choose (historyMap history)))) := by
  obtain ⟨select, hselect, heq⟩ := hpolicy.exists_selector_eq
  have haction := (Primrec.dom_finite actionMap).to_comp
  have hcomputable := Policy.computable_pure _ (haction.comp (hselect.comp htranslate))
  have hagree : (fun history : History A₂ O₂ =>
      PMF.pure (actionMap (select (translate history.encode)))) =
      (fun history => PMF.pure (actionMap (choose (historyMap history)))) := by
    funext history
    rw [hencode, heq]
  exact hagree ▸ hcomputable

example : Policy.Computable (fun _ : History Bool Bool => PMF.pure true) :=
  Policy.computable_pure (fun _ => true) (Computable.const true)

end GrainOfTruth
