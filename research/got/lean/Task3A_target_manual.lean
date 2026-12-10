import Library.GrainOfTruth.Games.FiniteGames
import Mathlib.Computability.RecursiveIn

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite

/-- Singleton oracle set induced by an arbitrary deterministic Turing oracle `X : ℕ → Bool`. -/
def oracleSet (X : ℕ → Bool) : Set (ℕ →. ℕ) :=
  {fun n => Part.some (if X n then 1 else 0)}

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

/-- A policy `π` is `X`-computable if a single total `X`-computable function approximates
all action probabilities to error at most `2^{-k}`. -/
def PolicyComputableIn (X : ℕ → Bool) {Action Observation : Type*}
    [Primcodable Action] [Primcodable Observation]
    (policy : Policy Action Observation) : Prop :=
  ∃ approx : EncodedHistory Action Observation × Action × ℕ → RationalCode,
    _root_.ComputableIn (oracleSet X) approx ∧
      ∀ history action k,
        |((approx (History.encode history, action, k)).value : ℝ) -
          (policy history action).toReal| ≤ (1 : ℝ) / 2 ^ k

/-- Every `X`-computable deterministic opponent strategy is included in `P` with strictly positive
prior weight. -/
def CoversComputablePureOpponentsIn (X : ℕ → Bool) {m n : ℕ} {Index : Type}
    (P : FiniteSemimeasurePrior m n Index) : Prop :=
  ∀ move : EncodedHistory (Fin m) (Fin n) → Fin n,
    _root_.ComputableIn (oracleSet X) move →
    ∃ i : Index, 0 < P.weight i ∧ P.kernel i = ofPureOpponent (fun h => move h.encode)

/-- `X`-relativized preprocessor self-dominance of a stochastic opponent semimeasure mixture `P`:
for every `X`-computable history preprocessor `f`, there exist a uniform constant `c > 0`
and an injective re-indexing `emb : Index → Index` such that every component `i` has its
wrapped stochastic kernel `wrapKernel f (P.kernel i)` present at `emb i` with weight at least
`c * P.weight i`. -/
def PreprocessorSelfDominatingIn (X : ℕ → Bool) {m n : ℕ} {Index : Type}
    (P : FiniteSemimeasurePrior m n Index) : Prop :=
  ∀ f : EncodedHistory (Fin m) (Fin n) → EncodedHistory (Fin m) (Fin n),
    _root_.ComputableIn (oracleSet X) f →
    ∃ (c : ℝ) (emb : Index → Index),
      0 < c ∧ Function.Injective emb ∧
        ∀ i : Index,
          ENNReal.ofReal c * P.weight i ≤ P.weight (emb i) ∧
          P.kernel (emb i) = wrapKernel f (P.kernel i)

/-- Task 3A (Arbitrary Deterministic Turing Oracle `X : ℕ → Bool` Relativized Impossibility):
For EVERY deterministic Turing oracle `X : ℕ → Bool`, every finite game dimensions `m, n ≥ 1`,
every countable mixture `P` covering all `X`-computable pure opponents and self-dominating under
`X`-computable history preprocessors, and every `RewardableZeroCounterGame m n`, there exists
`ε > 0` (independent of `δ` and `π`) such that no `X`-computable (possibly randomized) policy `π`
can be uniformly `ε`-Bayes-optimal across reachable histories. -/
def Task3ARelativizedStatement : Prop :=
  ∀ (X : ℕ → Bool) (m n : ℕ) [NeZero m] [NeZero n]
    (Index : Type) (P : FiniteSemimeasurePrior m n Index),
    CoversComputablePureOpponentsIn X P →
    PreprocessorSelfDominatingIn X P →
    ∀ G : RewardableZeroCounterGame m n,
      ∃ ε : ℝ, 0 < ε ∧
        ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
          ∀ π : Policy (Fin m) (Fin n), PolicyComputableIn X π →
            ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
              PolicyComputableIn X ρ ∧
              0 < π.historyMass h ∧ 0 < G.evidence P h ∧
              G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h

namespace Aux_n8_dense_gap_case_ge3

section Computability

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {O : Set (ℕ →. ℕ)} {X : ℕ → Bool}

private theorem computableIn_comp {f : β → γ} {g : α → β}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => f (g a)) := by
  unfold ComputableIn RecursiveIn at *
  apply (Nat.RecursiveIn.comp hf hg).of_eq
  intro n
  cases Encodable.decode (α := α) n <;> simp [Encodable.encodek]

private theorem computableIn_pair {f : α → β} {g : α → γ}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => (f a, g a)) := by
  unfold ComputableIn RecursiveIn at *
  apply (Nat.RecursiveIn.pair hf hg).of_eq
  intro n
  cases Encodable.decode (α := α) n <;> simp [Seq.seq]

private theorem computableIn_cond {test : α → Bool} {f g : α → β}
    (ht : ComputableIn O test) (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => bif test a then f a else g a) :=
  computableIn_comp (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).computableIn (computableIn_pair ht (computableIn_pair hf hg))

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

private theorem vectorIn {j : ℕ} (f : Fin j → α → β)
    (hf : ∀ i, ComputableIn O (f i)) :
    ∃ g : α → List β, ComputableIn O g ∧ ∀ x, g x = List.ofFn (fun i => f i x) := by
  induction j with
  | zero => exact ⟨fun _ => [], ComputableIn.const [], by simp⟩
  | succ j ih =>
    obtain ⟨g, hg, hEq⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    exact ⟨fun x => f 0 x :: g x,
      computableIn_comp Primrec.list_cons.computableIn (computableIn_pair (hf 0) hg),
      fun x => by dsimp only; rw [hEq, List.ofFn_succ]⟩

private theorem finiteTableIn {D : Type*} [Primcodable D] [Finite D] (f : Fin j → α → D)
    (hf : ∀ i, ComputableIn O (f i)) (fallback : D) (table : (Fin j → D) → β) :
    ComputableIn O (fun x => table (fun i => f i x)) := by
  obtain ⟨g, hg, heq⟩ := vectorIn f hf
  let read (xs : List D) (i : Fin j) := xs.getD i.val fallback
  have hvec : Primrec (fun xs : List D => List.Vector.ofFn (read xs)) :=
    Primrec.vector_ofFn fun i => (Primrec.list_getD fallback).comp Primrec.id
      (Primrec.const i.val)
  have ht : Primrec (fun xs : List.Vector D j => table xs.get) := Primrec.dom_finite _
  have H := computableIn_comp (ht.comp hvec).computableIn hg
  convert H using 1
  funext x
  congr 1
  funext i
  simp [heq, read, List.getD_eq_getElem?_getD, List.Vector.get_ofFn]

end Computability

section PolicyComputations

variable {O : Set (ℕ →. ℕ)} {X : ℕ → Bool}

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

private theorem select_of_list {Input Action : Type*}
    [Primcodable Input] [Primcodable Action] (test : Input → Action → Bool)
    (htest : ∀ a, ComputableIn O (fun input => test input a))
    (fallback : Action) (actions : List Action) :
    ∃ select : Input → Action, ComputableIn O select ∧
      ∀ input, (∃ a ∈ actions, test input a = true) → test input (select input) = true := by
  induction actions with
  | nil => exact ⟨fun _ => fallback, ComputableIn.const fallback, by simp⟩
  | cons a actions ih =>
    obtain ⟨select, hselect, hgood⟩ := ih
    refine ⟨fun input => bif test input a then a else select input,
      computableIn_cond (htest a) (ComputableIn.const a) hselect, ?_⟩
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
private theorem exists_pure_selector {Action Observation : Type*}
    [Fintype Action] [Primcodable Action] [Primcodable Observation]
    {policy : Policy Action Observation} (hpolicy : PolicyComputableIn X policy) :
    ∃ select : EncodedHistory Action Observation → Action, ComputableIn (oracleSet X) select ∧
      ∀ history, (1 : ℝ) / (2 * Fintype.card Action) ≤
        (policy history (select (History.encode history))).toReal := by
  classical
  obtain ⟨approx, happrox, herror⟩ := hpolicy
  obtain ⟨fallback, _⟩ := (policy []).support_nonempty
  have : Nonempty Action := ⟨fallback⟩
  let scale := 4 * Fintype.card Action
  have hs : 0 < scale := Nat.mul_pos (by decide) Fintype.card_pos
  have hc : (0 : ℝ) < (Fintype.card Action : ℝ) := by exact_mod_cast Fintype.card_pos
  let precision := 2 * Fintype.card Action
  have hprecision : (1 : ℝ) / 2 ^ precision ≤ 1 / (scale : ℝ) := by
    apply one_div_le_one_div_of_le (by exact_mod_cast hs)
    let k := Fintype.card Action
    have hk : (k : ℝ) + 1 ≤ 2 ^ k := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k))
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ) + 1) hk 2
    change ((4 * k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k)
    rw [mul_comm 2 k, pow_mul]
    push_cast
    nlinarith only [hsq, sq_nonneg ((k : ℝ) - 1)]
  let test := fun input action => meetsThreshold scale (approx (input, action, precision))
  have htest (action : Action) : ComputableIn (oracleSet X) (fun input => test input action) :=
    computableIn_comp (primrec_meetsThreshold scale).computableIn
      (computableIn_comp happrox
        (computableIn_pair ComputableIn.id (ComputableIn.const (action, precision))))
  obtain ⟨select, hselect, hgood⟩ :=
    select_of_list test htest fallback Finset.univ.toList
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
    have hlower := (abs_le.mp ((herror history action precision).trans hprecision)).1
    rw [huniform'] at hmass
    simp only [div_eq_mul_inv, one_mul] at hlower hmass ⊢
    linarith only [hlower, hmass]
  have hselected := (meetsThreshold_iff scale hs _).1
    (hgood (History.encode history) ⟨action, by simp, hpass⟩)
  have hupper := (abs_le.mp
    ((herror history (select (History.encode history)) precision).trans hprecision)).2
  rw [hhalf]
  simp only [div_eq_mul_inv, one_mul] at hselected hupper ⊢
  linarith only [hselected, hupper]

private theorem encode_injective {Action Observation : Type*} : Function.Injective
    (History.encode : History Action Observation → EncodedHistory Action Observation) := by
  let decode := fun round : Action × Observation × RationalCode =>
    (round.1, (⟨round.2.1, round.2.2.value⟩ : Percept Observation))
  have decoded (h : History Action Observation) : h.encode.map decode = h := by
    induction h with
    | nil => rfl
    | cons round tail ih =>
      rcases round with ⟨action, ⟨observation, reward⟩⟩
      simp only [History.encode, List.map_cons, decode, RationalCode.value_encode] at ih ⊢
      rw [ih]
  intro x y same
  rw [← decoded x, ← decoded y, same]

/-- Updating the policy at one fixed history preserves its computability. -/
private theorem forceAction_computable {Action Observation : Type*} [Primcodable Action] [Primcodable Observation]
    (policy : Policy Action Observation) (computable : PolicyComputableIn X policy)
    (history : History Action Observation) (action : Action) :
    PolicyComputableIn X (ChronologicalPrior.forceAction policy history action) := by
  classical
  obtain ⟨approx, ha, accurate⟩ := computable
  obtain ⟨fixed, hf, fixedAccurate⟩ := Policy.computable_pure (fun _ => action)
    (Computable.const action : Computable (fun _ : EncodedHistory Action Observation => action))
  let test := fun input : EncodedHistory Action Observation × Action × ℕ =>
    decide (input.1 = history.encode)
  have computableTest : Computable test :=
    (Primrec₂.to_comp Primrec.eq.decide).comp Computable.fst (Computable.const history.encode)
  refine ⟨fun input => cond (test input) (fixed input) (approx input),
    computableIn_cond computableTest.computableIn hf.computableIn ha, ?_⟩
  intro h a n
  by_cases same : h = history
  · simpa [test, same, ChronologicalPrior.forceAction] using
      fixedAccurate history a n
  · have different : h.encode ≠ history.encode := fun eq => same (encode_injective eq)
    simpa [test, different, ChronologicalPrior.forceAction, same] using accurate h a n

end PolicyComputations

section PurePolicy

private abbrev E (m n : ℕ) := EncodedHistory (Fin m) (Fin n)
variable {m n : ℕ} {X : ℕ → Bool}

private theorem pureIn (pick : E m n → Fin m)
    (hp : ComputableIn (oracleSet X) pick) :
    PolicyComputableIn X (fun h => PMF.pure (pick h.encode)) := by
  let table (p : Fin m × Fin m) : RationalCode :=
    RationalCode.encode (if p.1 = p.2 then 1 else 0)
  refine ⟨fun p => table (p.2.1, pick p.1), computableIn_comp
    (Primrec.dom_finite table).computableIn (computableIn_pair
      (computableIn_comp ComputableIn.fst ComputableIn.snd)
      (computableIn_comp hp ComputableIn.fst)), ?_⟩
  intro h a k
  by_cases ha : a = pick h.encode
  · subst a
    simp [table, RationalCode.value_encode, PMF.pure_apply]
  · simp [table, RationalCode.value_encode, PMF.pure_apply, ha]

end PurePolicy

private theorem exists_bucket_approx_in (X : ℕ → Bool) {m n : ℕ} [NeZero m] [NeZero n]
    (π : Policy (Fin m) (Fin n)) (hπ : PolicyComputableIn X π) (err : ℝ) (herr : 0 < err) :
    ∃ M : ℕ, 0 < M ∧ ∃ pHat : Enc m n → Fin m → Fin (M + 1),
      (∀ r, ComputableIn (oracleSet X) (fun u => pHat u r)) ∧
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
  refine ⟨M, hM, pHat, ?_, ?_⟩
  · intro r
    exact computableIn_comp (probabilityBucket_primrec M).computableIn
      (computableIn_comp happrox (computableIn_pair ComputableIn.id (ComputableIn.const (r, M))))
  · intro h r
    have hp1 : (π h r).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top ((π h).coe_le_one r)
    exact (probabilityBucket_error M hM _ _ ENNReal.toReal_nonneg hp1 _ (herror h r M)).trans
      (by linarith only [hprec, hstep])

private theorem exists_stage_tools_in (X : ℕ → Bool) {m n : ℕ} [NeZero m] [NeZero n]
    (G : RewardableZeroCounterGame m n) (π : Policy (Fin m) (Fin n)) (hπ : PolicyComputableIn X π)
    (v γ τ a θ : ℝ)
    (hv : ∀ p : PMF (Fin m), ∃ b : Fin n, (∑ r : Fin m, (p r).toReal * (G.payoff r b : ℝ)) ≤ v)
    (hγ : ∀ r : Fin m, ∃ b : Fin n, v + γ ≤ (G.payoff r b : ℝ))
    (hτ : 0 < τ) (ha : 0 < a) (haτ : a / (2 * (m : ℝ)) ≤ τ / 4)
    (hθ : θ = 4 * a) (ha1 : a ≤ 1 / 16) :
    ∃ (detect : Enc m n → Bool) (base : Enc m n → Fin n)
      (bestAct : Enc m n → Fin m) (bestOpp : Enc m n → Fin n)
      (cert : History (Fin m) (Fin n) → Finset (Fin m)),
      ComputableIn (oracleSet X) detect ∧ ComputableIn (oracleSet X) base ∧
      ComputableIn (oracleSet X) bestAct ∧ ComputableIn (oracleSet X) bestOpp ∧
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
  obtain ⟨M, _, pHat, hpHat, hpError⟩ := exists_bucket_approx_in X π hπ e he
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
    finiteTableIn (fun r u => pHat u r) hpHat 0 detected,
    finiteTableIn (fun r u => pHat u r) hpHat 0 minMove,
    finiteTableIn (fun r u => pHat u r) hpHat 0 (fun x => (best x).1),
    finiteTableIn (fun r u => pHat u r) hpHat 0 (fun x => (best x).2),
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

variable {m n : ℕ}

private lemma decode_encode (h : History (Fin m) (Fin n)) : decodeHistory h.encode = h := by
  induction h with
  | nil => rfl
  | cons r h ih =>
    obtain ⟨a, ⟨b, q⟩⟩ := r
    simp [History.encode, decodeHistory] at ih ⊢
    exact ih

private lemma marker_floor {X : ℕ → Bool} {Index : Type}
    (P : FiniteSemimeasurePrior m n Index) (cover : CoversComputablePureOpponentsIn X P)
    (G : RewardableZeroCounterGame m n) (π : Policy (Fin m) (Fin n))
    (select : Enc m n → Fin m) (moveSelect : Enc m n → Fin n)
    (hm : ComputableIn (oracleSet X) moveSelect)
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

section ReplayComputability

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {O : Set (ℕ →. ℕ)}

private theorem computableIn_eq {f g : α → β} (hf : ComputableIn O f)
    (h : ∀ a, f a = g a) : ComputableIn O g :=
  hf.of_eq fun a => congrArg Part.some (h a)

private theorem computableIn_natRec {g : α → β} {step : α × ℕ × β → β}
    (hg : ComputableIn O g) (hs : ComputableIn O step) :
    ComputableIn O (fun p : α × ℕ => Nat.rec (motive := fun _ => β) (g p.1) (fun k b => step (p.1, k, b)) p.2) := by
  unfold ComputableIn RecursiveIn at hg hs ⊢
  apply (Nat.RecursiveIn.prec hg hs).of_eq
  intro x
  rcases hu : Nat.unpair x with ⟨a, k⟩
  have hx : x = Nat.pair a k := by
    simpa only [hu] using (Nat.pair_unpair x).symm
  subst x
  rw [Encodable.decode_prod_val]
  simp only [Nat.unpair_pair, Encodable.decode_nat]
  clear hu
  cases ha : Encodable.decode (α := α) a with
  | none =>
    simp only [Option.bind_none]
    induction k with
    | zero => simp
    | succ k ih =>
      change Part.bind _ _ = _
      rw [ih]
      simp
  | some a' =>
    simp only [Option.bind_some, Option.map_some]
    induction k with
    | zero => rfl
    | succ k ih =>
      change Part.bind _ _ = _
      rw [ih]
      simp [ha]

private theorem rangeMapIn {bound : α → ℕ} {f : α → ℕ → β}
    (hbound : ComputableIn O bound) (hf : ComputableIn₂ O f) :
    ComputableIn O (fun a => (List.range (bound a)).map (f a)) := by
  let step (p : α × ℕ × List β) := p.2.2 ++ [f p.1 p.2.1]
  have hs : ComputableIn O step :=
    computableIn_comp (Computable.list_concat (α := β)).computableIn
      (computableIn_pair (computableIn_comp ComputableIn.snd ComputableIn.snd)
        (computableIn_comp hf (computableIn_pair ComputableIn.fst
          (computableIn_comp ComputableIn.fst ComputableIn.snd))))
  refine computableIn_eq (computableIn_comp (computableIn_natRec (ComputableIn.const []) hs)
    (computableIn_pair ComputableIn.id hbound)) ?_
  intro a
  induction bound a with
  | zero => rfl
  | succ k ih =>
    change Nat.rec (motive := fun _ => List β) [] (fun i xs => xs ++ [f a i]) k = _ at ih
    change (Nat.rec (motive := fun _ => List β) [] (fun i xs => xs ++ [f a i]) k) ++ [f a k] =
      (List.range (k + 1)).map (f a)
    rw [ih, List.range_succ, List.map_append]
    rfl

private theorem firstDetectionIn {m n : ℕ} (detect : Enc m n → Bool)
    (hd : ComputableIn O detect) : ComputableIn O (firstDetection detect) := by
  have hlength : Primrec (List.length : Enc m n → ℕ) := Primrec.list_length
  have hroot := Primrec.nat_sqrt.comp hlength
  have hsquare := Primrec.nat_mul.comp hroot hroot
  let bound (u : Enc m n) := min (u.length - (Nat.sqrt u.length) ^ 2) (Nat.sqrt u.length)
  let candidate (u : Enc m n) (i : ℕ) := (Nat.sqrt u.length) ^ 2 + i + 1
  have hbound : Primrec bound := by
    simpa only [bound, pow_two] using
      Primrec.nat_min.comp (Primrec.nat_sub.comp hlength hsquare) hroot
  have hcandidate : Primrec₂ candidate := by
    simpa only [candidate, pow_two, Nat.succ_eq_add_one] using
      Primrec.succ.comp₂ (Primrec.nat_add.comp₂ (hsquare.comp₂ Primrec₂.left) Primrec₂.right)
  have htake : Primrec₂ (fun (u : Enc m n) (i : ℕ) => u.take i) :=
    Primrec.list_take.comp Primrec.snd Primrec.fst
  have hdetectPrefix : ComputableIn₂ O (fun (u : Enc m n) i => detect (u.take (candidate u i))) :=
    computableIn_comp hd (computableIn_comp htake.computableIn
      (computableIn_pair ComputableIn.fst hcandidate.computableIn))
  have htests := rangeMapIn hbound.computableIn hdetectPrefix
  have hindex : Primrec (fun xs : List Bool => xs.findIdx id) :=
    Primrec.list_findIdx Primrec.id Primrec.snd
  have hcandidates := Primrec.list_map (Primrec.list_range.comp hbound) hcandidate
  refine computableIn_eq
    (computableIn_comp Primrec.list_getElem?.computableIn
      (computableIn_pair hcandidates.computableIn (computableIn_comp hindex.computableIn htests))) ?_
  intro u
  unfold firstDetection
  rw [List.find?_eq_getElem?_findIdx]
  congr 1
  simp only [List.findIdx_map]
  rfl

private theorem alignedIn {m n : ℕ} (bestAct : Enc m n → Fin m)
    (ha : ComputableIn O bestAct) : ComputableIn₂ O (aligned bestAct) := by
  have htake : Primrec₂ (fun (u : Enc m n) (i : ℕ) => u.take i) :=
    Primrec.list_take.comp Primrec.snd Primrec.fst
  let alignTest (p : (ℕ × Enc m n) × ℕ) (a : Fin m) :=
    decide (p.2 < p.1.1) || (p.1.2[p.2]?).any (fun r => r.1 == a)
  have htest : Primrec₂ alignTest := by
    have hist : Primrec (fun p : ((ℕ × Enc m n) × ℕ) × Fin m => p.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have idx : Primrec (fun p : ((ℕ × Enc m n) × ℕ) × Fin m => p.1.2) :=
      Primrec.snd.comp Primrec.fst
    have start : Primrec (fun p : ((ℕ × Enc m n) × ℕ) × Fin m => p.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    apply Primrec.or.comp ((Primrec.nat_lt.comp idx start).decide)
    refine (Primrec.option_casesOn (Primrec.list_getElem?.comp hist idx) (Primrec.const false)
      ((Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)).to₂)).of_eq ?_
    rintro ⟨⟨⟨start, u⟩, i⟩, a⟩
    change (u[i]?).casesOn false (fun r => r.1 == a) = (u[i]?).any (fun r => r.1 == a)
    cases u[i]? <;> rfl
  have hprefixArgs : ComputableIn O (fun p : (ℕ × Enc m n) × ℕ => (p.1.2, p.2)) :=
    (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).computableIn
  have hprefix : ComputableIn O (fun p : (ℕ × Enc m n) × ℕ => p.1.2.take p.2) :=
    computableIn_comp htake.computableIn hprefixArgs
  have hrow : ComputableIn O (fun p : (ℕ × Enc m n) × ℕ => bestAct (p.1.2.take p.2)) :=
    computableIn_comp ha hprefix
  have htestArgs : ComputableIn O
      (fun p : (ℕ × Enc m n) × ℕ => (p, bestAct (p.1.2.take p.2))) :=
    computableIn_pair ComputableIn.id hrow
  have htestIn : ComputableIn₂ O (fun (p : ℕ × Enc m n) (i : ℕ) =>
      alignTest (p, i) (bestAct (p.2.take i))) := by
    change ComputableIn O (fun p : (ℕ × Enc m n) × ℕ =>
      alignTest p (bestAct (p.1.2.take p.2)))
    have ht := Primrec₂.computableIn₂ (O := O) htest
    change ComputableIn O (fun q : ((ℕ × Enc m n) × ℕ) × Fin m => alignTest q.1 q.2) at ht
    refine computableIn_comp
      (f := fun q : ((ℕ × Enc m n) × ℕ) × Fin m => alignTest q.1 q.2)
      (g := fun p : (ℕ × Enc m n) × ℕ => (p, bestAct (p.1.2.take p.2))) ?_ ?_
    · exact ht
    · exact htestArgs
  have hall : Primrec (fun xs : List Bool => xs.all id) :=
    Primrec.list_all Primrec.id Primrec.snd
  have hlength : Primrec (List.length : Enc m n → ℕ) := Primrec.list_length
  exact computableIn_eq (computableIn_comp hall.computableIn
    (rangeMapIn (hlength.comp Primrec.snd).computableIn htestIn)) (fun p => by
      simp only [aligned, List.all_map]
      rfl)

private theorem block_replay_in {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (select : Enc m n → Fin m) (base : Enc m n → Fin n)
    (detect : Enc m n → Bool) (bestAct : Enc m n → Fin m) (bestOpp : Enc m n → Fin n)
    (hs : ComputableIn O select) (hb : ComputableIn O base)
    (hd : ComputableIn O detect) (ha : ComputableIn O bestAct)
    (ho : ComputableIn O bestOpp) :
    ComputableIn O (blockReplay G select base detect bestAct bestOpp) := by
  have hlength : Primrec (List.length : Enc m n → ℕ) := Primrec.list_length
  have hroot := Primrec.nat_sqrt.comp hlength
  have hsquare := Primrec.nat_mul.comp hroot hroot
  have hmarker :
      ComputableIn O (fun u : Enc m n => decide (Games.FullLengthPrior.marker u.length)) := by
    simpa only [Games.FullLengthPrior.marker, pow_two] using
      ((Primrec.eq.comp hsquare hlength).decide).computableIn (O := O)
  have hfirst := firstDetectionIn detect hd
  have haligned : ComputableIn O (fun p : ℕ × Enc m n => aligned bestAct p.1 p.2) :=
    alignedIn bestAct ha
  let test (u : Enc m n) (first : Option ℕ) :=
    first.isSome && aligned bestAct (first.getD 0) u
  have hget : Primrec (fun x : Option ℕ => x.getD 0) := by
    exact (Primrec.option_casesOn Primrec.id (Primrec.const 0) Primrec₂.right).of_eq
      (fun x => by cases x <;> rfl)
  have hsome : Primrec (fun x : Option ℕ => x.isSome) := by
    exact (Primrec.option_casesOn Primrec.id (Primrec.const false) (Primrec₂.const true)).of_eq
      (fun x => by cases x <;> rfl)
  have hstart : ComputableIn O (fun u => (firstDetection detect u).getD 0) :=
    computableIn_comp hget.computableIn hfirst
  have hfound : ComputableIn O (fun u => (firstDetection detect u).isSome) :=
    computableIn_comp hsome.computableIn hfirst
  have hargs : ComputableIn O (fun u => ((firstDetection detect u).getD 0, u)) :=
    computableIn_pair hstart ComputableIn.id
  have hmatches : ComputableIn O (fun u => aligned bestAct ((firstDetection detect u).getD 0) u) := by
    refine computableIn_comp (f := fun p : ℕ × Enc m n => aligned bestAct p.1 p.2)
      (g := fun u : Enc m n => ((firstDetection detect u).getD 0, u)) ?_ ?_
    · exact haligned
    · exact hargs
  have htestArgs : ComputableIn O (fun u =>
      ((firstDetection detect u).isSome, aligned bestAct ((firstDetection detect u).getD 0) u)) :=
    computableIn_pair hfound hmatches
  have htestFinal : ComputableIn O (fun u => test u (firstDetection detect u)) := by
    refine computableIn_comp (f := fun b : Bool × Bool => b.1 && b.2)
      (g := fun u : Enc m n =>
        ((firstDetection detect u).isSome, aligned bestAct ((firstDetection detect u).getD 0) u))
      ?_ ?_
    · exact Primrec.and.computableIn
    · exact htestArgs
  have hcounter : ComputableIn O (fun u => G.counterMove (select u)) :=
    computableIn_comp (Primrec.dom_finite G.counterMove).computableIn hs
  have hnonmarker : ComputableIn O (fun u =>
      bif test u (firstDetection detect u) then bestOpp u else base u) :=
    computableIn_cond htestFinal ho hb
  have hcompute : ComputableIn O (fun u =>
      bif decide (Games.FullLengthPrior.marker u.length) then G.counterMove (select u)
      else bif test u (firstDetection detect u) then bestOpp u else base u) :=
    computableIn_cond hmarker hcounter hnonmarker
  refine computableIn_eq hcompute ?_
  intro u
  by_cases hm : Games.FullLengthPrior.marker u.length
  · simp [blockReplay, hm]
  · simp only [blockReplay, hm, decide_false, Bool.cond_false, ite_false]
    cases firstDetection detect u <;> simp [test, Bool.cond_eq_ite]

end ReplayComputability

end Aux_n8_dense_gap_case_ge3

open Aux_n8_dense_gap_case_ge3 in
lemma task3a_near_one_all (X : ℕ → Bool) (m n : ℕ) [NeZero m] [NeZero n]
    (Index : Type) (P : FiniteSemimeasurePrior m n Index)
    (hcov : CoversComputablePureOpponentsIn X P)
    (hself : PreprocessorSelfDominatingIn X P)
    (G : RewardableZeroCounterGame m n) :
    ∃ δ₁ : ℝ, δ₁ < 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ δ : ℝ, δ₁ ≤ δ → δ < 1 →
        ∀ π : Policy (Fin m) (Fin n), PolicyComputableIn X π →
          ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
            PolicyComputableIn X ρ ∧
            0 < π.historyMass h ∧ 0 < G.evidence P h ∧
            G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h := by
  classical
  -- Square-length markers permit the replay argument with any nonempty column alphabet.
  obtain ⟨μ, v, γ, hμ0, hμ1, hμ, hv0, hv, hγ0, hγ1, hγ⟩ := finite_game_floors G
  obtain ⟨cWrap, emb, hcWrap, hinj, hw⟩ :=
    hself finiteMarkerCut finiteMarkerCut_computable.computableIn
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
  suffices ∃ h ρ, PolicyComputableIn X ρ ∧ 0 < π.historyMass h ∧ 0 < G.evidence P h ∧
      G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h by
    obtain ⟨h, ρ, hρ, hπh, hPh, hgain⟩ := this
    exact ⟨h, ρ, hρ, hπh, hPh, by linarith [show 0 < ε by positivity]⟩
  obtain ⟨select, hselect, hmass⟩ := exists_pure_selector hπ
  have hfloor (h : History (Fin m) (Fin n)) : p₀ ≤ (π h (select h.encode)).toReal := by
    simpa [p₀] using hmass h
  have hselectPos (h : History (Fin m) (Fin n)) : 0 < π h (select h.encode) := by
    exact (ENNReal.toReal_pos_iff.mp (hp₀.trans_le (hfloor h))).1
  obtain ⟨detect, base, bestAct, bestOpp, cert, hdetect, hbaseComp, hact, hopp,
      hdet, hbaseLow, hbase, hbestPos, hrew, hcert, hmiss⟩ :=
    exists_stage_tools_in X G π hπ v γ τ a (4 * a) hv hγ hτ ha0 hgrid rfl ha16
  let moveSelect := blockReplay G select base detect bestAct bestOpp
  let move := fun w : History (Fin m) (Fin n) => moveSelect w.encode
  have hmoveComp : ComputableIn (oracleSet X) moveSelect :=
    block_replay_in G select base detect bestAct bestOpp hselect hbaseComp hdetect hact hopp
  have hmoveAt (w : History (Fin m) (Fin n)) (hw : Games.FullLengthPrior.marker w.length) :
      move w = G.counterMove (select w.encode) := by
    apply block_replay_at_marker
    simpa [History.encode] using hw
  obtain ⟨c, hc, hcTree, hnear⟩ :=
    marker_floor P hcov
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
      ∃ ρ : Policy (Fin m) (Fin n), PolicyComputableIn X ρ ∧ W + ε < G.normalizedValue P ρ δ h := by
    by_contra! hnone
    have hC : PolicyComputableIn X C :=
      pureIn (fun _ : Enc m n => rStar) (ComputableIn.const rStar)
    have hF (r : Fin m) : F r ≤ W + ε :=
      hnone _ (forceAction_computable π hπ h r)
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
      ∃ w ρ, PolicyComputableIn X ρ ∧ 0 < π.historyMass w ∧ 0 < G.evidence P w ∧
        G.normalizedValue P π δ w + ε < G.normalizedValue P ρ δ w := by
    obtain ⟨ρ, hρ, hgain⟩ := liftMarker hgap
    exact ⟨h, ρ, hρ, (reachable h hh).1, (reachable h hh).2, hgain⟩
  -- Detection gives a profitable replay. Otherwise, a positive reward at the
  -- marker freezes the wrapped kernels at the current history.
  by_cases hdetected : ∃ u, MarkerTree G π select move u ∧ safe <+: u ∧
      u.length ≤ j ^ 2 + j ∧ detect u.encode = true
  · obtain ⟨u, hu, hgain⟩ :=
      detected_mixture_loss G P π select base detect bestAct bestOpp cert h j c v γ τ a (4 * a) δ d
        hd hδd hδ1 ha0 ha16 hγ0 haγ rfl hprod hv0 hbase hdet hbestPos hrew
        hcert hmiss hc hcTree hlen hratio htail hdetected
    exact ⟨u, _, pureIn bestAct hact, (reachable u hu).1, (reachable u hu).2,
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
    have hlower := wrapped_marker_bound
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


namespace Aux_task3a_bounded_discount_gap

open Filter Topology

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {O : Set (ℕ →. ℕ)} {X : ℕ → Bool}

private theorem computableIn_comp {f : β → γ} {g : α → β}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => f (g a)) := by
  unfold ComputableIn RecursiveIn at *
  apply (Nat.RecursiveIn.comp hf hg).of_eq
  intro n
  cases Encodable.decode (α := α) n <;> simp [Encodable.encodek]

private theorem computableIn_pair {f : α → β} {g : α → γ}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => (f a, g a)) := by
  unfold ComputableIn RecursiveIn at *
  apply (Nat.RecursiveIn.pair hf hg).of_eq
  intro n
  cases Encodable.decode (α := α) n <;> simp [Seq.seq]

private theorem computableIn_cond {test : α → Bool} {f g : α → β}
    (ht : ComputableIn O test) (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => bif test a then f a else g a) :=
  computableIn_comp (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).computableIn (computableIn_pair ht (computableIn_pair hf hg))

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

private theorem select_of_list {Input Action : Type*}
    [Primcodable Input] [Primcodable Action] (test : Input → Action → Bool)
    (htest : ∀ a, ComputableIn O (fun input => test input a))
    (fallback : Action) (actions : List Action) :
    ∃ select : Input → Action, ComputableIn O select ∧
      ∀ input, (∃ a ∈ actions, test input a = true) → test input (select input) = true := by
  induction actions with
  | nil => exact ⟨fun _ => fallback, ComputableIn.const fallback, by simp⟩
  | cons a actions ih =>
    obtain ⟨select, hselect, hgood⟩ := ih
    refine ⟨fun input => bif test input a then a else select input,
      computableIn_cond (htest a) (ComputableIn.const a) hselect, ?_⟩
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
private theorem exists_pure_selector {Action Observation : Type*}
    [Fintype Action] [Primcodable Action] [Primcodable Observation]
    {policy : Policy Action Observation} (hpolicy : PolicyComputableIn X policy) :
    ∃ select : EncodedHistory Action Observation → Action, ComputableIn (oracleSet X) select ∧
      ∀ history, (1 : ℝ) / (2 * Fintype.card Action) ≤
        (policy history (select (History.encode history))).toReal := by
  classical
  obtain ⟨approx, happrox, herror⟩ := hpolicy
  obtain ⟨fallback, _⟩ := (policy []).support_nonempty
  have : Nonempty Action := ⟨fallback⟩
  let scale := 4 * Fintype.card Action
  have hs : 0 < scale := Nat.mul_pos (by decide) Fintype.card_pos
  have hc : (0 : ℝ) < (Fintype.card Action : ℝ) := by exact_mod_cast Fintype.card_pos
  let precision := 2 * Fintype.card Action
  have hprecision : (1 : ℝ) / 2 ^ precision ≤ 1 / (scale : ℝ) := by
    apply one_div_le_one_div_of_le (by exact_mod_cast hs)
    let k := Fintype.card Action
    have hk : (k : ℝ) + 1 ≤ 2 ^ k := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k))
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ) + 1) hk 2
    change ((4 * k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k)
    rw [mul_comm 2 k, pow_mul]
    push_cast
    nlinarith only [hsq, sq_nonneg ((k : ℝ) - 1)]
  let test := fun input action => meetsThreshold scale (approx (input, action, precision))
  have htest (action : Action) : ComputableIn (oracleSet X) (fun input => test input action) :=
    computableIn_comp (primrec_meetsThreshold scale).computableIn
      (computableIn_comp happrox
        (computableIn_pair ComputableIn.id (ComputableIn.const (action, precision))))
  obtain ⟨select, hselect, hgood⟩ :=
    select_of_list test htest fallback Finset.univ.toList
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
    have hlower := (abs_le.mp ((herror history action precision).trans hprecision)).1
    rw [huniform'] at hmass
    simp only [div_eq_mul_inv, one_mul] at hlower hmass ⊢
    linarith only [hlower, hmass]
  have hselected := (meetsThreshold_iff scale hs _).1
    (hgood (History.encode history) ⟨action, by simp, hpass⟩)
  have hupper := (abs_le.mp
    ((herror history (select (History.encode history)) precision).trans hprecision)).2
  rw [hhalf]
  simp only [div_eq_mul_inv, one_mul] at hselected hupper ⊢
  linarith only [hselected, hupper]

private theorem encode_injective {Action Observation : Type*} : Function.Injective
    (History.encode : History Action Observation → EncodedHistory Action Observation) := by
  let decode := fun round : Action × Observation × RationalCode =>
    (round.1, (⟨round.2.1, round.2.2.value⟩ : Percept Observation))
  have decoded (h : History Action Observation) : h.encode.map decode = h := by
    induction h with
    | nil => rfl
    | cons round tail ih =>
      rcases round with ⟨action, ⟨observation, reward⟩⟩
      simp only [History.encode, List.map_cons, decode, RationalCode.value_encode] at ih ⊢
      rw [ih]
  intro x y same
  rw [← decoded x, ← decoded y, same]

/-- Updating the policy at one fixed history preserves its computability. -/
private theorem forceAction_computable {Action Observation : Type*} [Primcodable Action] [Primcodable Observation]
    (policy : Policy Action Observation) (computable : PolicyComputableIn X policy)
    (history : History Action Observation) (action : Action) :
    PolicyComputableIn X (ChronologicalPrior.forceAction policy history action) := by
  classical
  obtain ⟨approx, ha, accurate⟩ := computable
  obtain ⟨fixed, hf, fixedAccurate⟩ := Policy.computable_pure (fun _ => action)
    (Computable.const action : Computable (fun _ : EncodedHistory Action Observation => action))
  let test := fun input : EncodedHistory Action Observation × Action × ℕ =>
    decide (input.1 = history.encode)
  have computableTest : Computable test :=
    (Primrec₂.to_comp Primrec.eq.decide).comp Computable.fst (Computable.const history.encode)
  refine ⟨fun input => cond (test input) (fixed input) (approx input),
    computableIn_cond computableTest.computableIn hf.computableIn ha, ?_⟩
  intro h a n
  by_cases same : h = history
  · simpa [test, same, ChronologicalPrior.forceAction] using
      fixedAccurate history a n
  · have different : h.encode ≠ history.encode := fun eq => same (encode_injective eq)
    simpa [test, different, ChronologicalPrior.forceAction, same] using accurate h a n

variable {m n : ℕ} [NeZero m] [NeZero n]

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

end Aux_task3a_bounded_discount_gap

open Aux_task3a_bounded_discount_gap in
lemma task3a_bounded_discount_gap (X : ℕ → Bool) (m n : ℕ) [NeZero m] [NeZero n]
    (Index : Type) (P : FiniteSemimeasurePrior m n Index)
    (hcov : CoversComputablePureOpponentsIn X P)
    (hself : PreprocessorSelfDominatingIn X P)
    (G : RewardableZeroCounterGame m n) (δ₁ : ℝ) (hδ₁ : δ₁ < 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ δ : ℝ, 0 ≤ δ → δ < δ₁ →
        ∀ π : Policy (Fin m) (Fin n), PolicyComputableIn X π →
          ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
            PolicyComputableIn X ρ ∧
            0 < π.historyMass h ∧ 0 < G.evidence P h ∧
            G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h := by
  classical
  -- Positive pure-opponent coverage suffices for the bounded discount range.
  by_cases hδ₁nonpos : δ₁ ≤ 0
  · exact ⟨1, zero_lt_one, fun δ hδ hlt => (hlt.not_ge (hδ₁nonpos.trans hδ)).elim⟩
  have hδ₁pos : 0 < δ₁ := lt_of_not_ge hδ₁nonpos
  choose best hbest using G.counter_best_pos
  obtain ⟨worst, hworst⟩ :=
    Finite.exists_min (fun a : Fin m => (G.payoff (best a) (G.counterMove a) : ℝ))
  let reward : ℝ := G.payoff (best worst) (G.counterMove worst)
  have hreward : 0 < reward := by
    dsimp only [reward]
    exact_mod_cast hbest worst
  let α : ℝ := 1 - max 0 δ₁
  have hα : 0 < α := by
    simpa [α, max_eq_right hδ₁pos.le] using sub_pos.mpr hδ₁
  have hα₁ : α ≤ 1 := sub_le_self _ (le_max_left _ _)
  have hreward₁ : reward ≤ 1 := by
    dsimp only [reward]
    exact_mod_cast G.payoff_le_one (best worst) (G.counterMove worst)
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  let c : ℝ := 1 / (2 * m)
  have hc : 0 < c := by dsimp [c]; positivity
  let η : ℝ := α ^ 2 * reward / 4
  have hη : 0 < η := by dsimp [η]; positivity
  let ε : ℝ := α ^ 2 * reward / (4 * (2 * m + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, ?_⟩
  intro δ hδ hδhigh π hπ
  have hd₁ : δ < 1 := hδhigh.trans hδ₁
  have hdiscount : α ≤ 1 - δ := sub_le_sub_left (hδhigh.le.trans (le_max_right _ _)) _
  obtain ⟨select, hselect, hmass⟩ := exists_pure_selector hπ
  simp only [Fintype.card_fin] at hmass
  let move := G.counterMove ∘ select
  obtain ⟨i, hi, hkernel⟩ := hcov move (computableIn_comp (f := G.counterMove) (g := select)
    (Primrec.dom_finite G.counterMove).computableIn hselect)
  -- Follow the likely action against its zero-payoff counter move.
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
    stable_tail E _ η hw hη hf hmono
  have hgood (t : ℕ) (ht : T ≤ t) : 1 - η < G.predictReal P (path t) (b t) := by
    have hh := htail t ht
    rw [← hpredict, mul_comm (1 - η)] at hh
    exact lt_of_mul_lt_mul_left hh (hw.trans_le (hf t)).le
  by_contra hn
  push Not at hn
  let W (u : History (Fin m) (Fin n)) := G.normalizedValue P π δ u
  let V (t : ℕ) := W (path t)
  let p (t : ℕ) (s : Fin n) := G.predictReal P (path t) s
  let Q (t : ℕ) (r : Fin m) (s : Fin n) :=
    (1 - δ) * (G.payoff r s : ℝ) + δ * W (finiteChild G (path t) r s)
  let F (t : ℕ) (r : Fin m) :=
    G.normalizedValue P (ChronologicalPrior.forceAction π (path t) r) δ (path t)
  have hbounds (u : History (Fin m) (Fin n)) : 0 ≤ W u ∧ W u ≤ 1 := by
    simpa [W, RewardableZeroCounterGame.finiteValue] using
      finite_to_infinite_window G P π δ hδ hd₁ 0 u
  have hdev (t : ℕ) (r : Fin m) : F t r ≤ V t + ε :=
    hn (path t) _ (forceAction_computable π hπ (path t) r)
      (hreach t) (hi.trans_le (hfloor t))
  have hforce (t : ℕ) (r : Fin m) : F t r = ∑ s : Fin n, p t s * Q t r s :=
    forced_value G P π δ hδ hd₁ (path t) r
  have hQ (t : ℕ) (r : Fin m) (s : Fin n) : 0 ≤ Q t r s ∧ Q t r s ≤ 1 := by
    have hl : 0 ≤ (G.payoff r s : ℝ) := by exact_mod_cast G.payoff_nonneg r s
    have hu : (G.payoff r s : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one r s
    have hv := hbounds (finiteChild G (path t) r s)
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hd₁.le) hl) (mul_nonneg hδ hv.1), ?_⟩
    calc
      Q t r s ≤ (1 - δ) * 1 + δ * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hd₁.le))
          (mul_le_mul_of_nonneg_left hv.2 hδ)
      _ = 1 := by ring
  -- A forced best response gives a lower bound once the counter is predictable.
  have hlower : α * reward - η - ε ≤ V T := by
    let r := best (a T)
    have hbestQ : α * reward ≤ Q T r (b T) := calc
      _ ≤ (1 - δ) * reward := mul_le_mul_of_nonneg_right hdiscount hreward.le
      _ ≤ (1 - δ) * (G.payoff r (b T) : ℝ) :=
        mul_le_mul_of_nonneg_left (hworst (a T)) (sub_nonneg.mpr hd₁.le)
      _ ≤ Q T r (b T) := le_add_of_nonneg_right (mul_nonneg hδ (hbounds _).1)
    have hrewardScale : α * reward ≤ 1 :=
      (mul_le_of_le_one_left hreward.le hα₁).trans hreward₁
    have hmul := mul_le_mul_of_nonneg_right (hgood T le_rfl).le
      (mul_nonneg hα.le hreward.le)
    have herror := mul_le_of_le_one_right hη.le hrewardScale
    have hgain : α * reward - η ≤ F T r := calc
      _ ≤ p T (b T) * (α * reward) := by
        change (1 - η) * (α * reward) ≤ p T (b T) * (α * reward) at hmul
        linarith only [hmul, herror]
      _ ≤ p T (b T) * Q T r (b T) := mul_le_mul_of_nonneg_left hbestQ ENNReal.toReal_nonneg
      _ ≤ ∑ s : Fin n, p T s * Q T r s :=
        Finset.single_le_sum (fun s _ => mul_nonneg ENNReal.toReal_nonneg (hQ T r s).1)
          (Finset.mem_univ (b T))
      _ = F T r := (hforce T r).symm
    linarith only [hgain, hdev T r]
  -- Near optimality and the likely action's mass bound control the value on the tail.
  have hupper (t : ℕ) (ht : T ≤ t) : V t ≤ δ * V (t + 1) + η + (2 * m) * ε := by
    let μ (r : Fin m) := (π (path t) r).toReal
    have hdiff : μ (a t) * (V t + ε - F t (a t)) ≤ ε := calc
      _ ≤ ∑ r : Fin m, μ r * (V t + ε - F t r) :=
        Finset.single_le_sum
          (fun r _ => mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hdev t r)))
          (Finset.mem_univ (a t))
      _ = ε := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        change (∑ r : Fin m, (π (path t) r).toReal) * (V t + ε) -
          (∑ r : Fin m, (π (path t) r).toReal * F t r) = ε
        rw [finite_policy_toReal_sum, ← normalized_first_action G P π (path t) δ hδ hd₁]
        change 1 * (V t + ε) - V t = ε
        ring
    have hscaled : c * (V t + ε - F t (a t)) ≤ ε :=
      (mul_le_mul_of_nonneg_right (hmass (path t))
        (sub_nonneg.mpr (hdev t (a t)))).trans hdiff
    have hloss : V t - F t (a t) ≤ (2 * m) * ε := by
      have hdiv : (V t + ε - F t (a t)) / (2 * m) ≤ ε := by
        simpa [c, div_eq_mul_inv, mul_comm] using hscaled
      have hh := (div_le_iff₀ (show (0 : ℝ) < 2 * m by positivity)).mp hdiv
      linarith only [hh, hε]
    have hQb : Q t (a t) (b t) = δ * V (t + 1) := by
      dsimp only [Q, V]
      rw [hzero, Rat.cast_zero, mul_zero, zero_add, hstep]
    have hchosen : F t (a t) ≤ δ * V (t + 1) + η := by
      rw [hforce, ← Finset.sum_erase_add _ _ (Finset.mem_univ (b t)), hQb]
      have hpSum : (∑ s ∈ Finset.univ.erase (b t), p t s) + p t (b t) ≤ 1 :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ (b t))).trans_le
          (finite_predictReal_sum_le G P (path t))
      have hpb : p t (b t) ≤ 1 :=
        ((Finset.single_le_sum (f := p t) (fun _ _ => ENNReal.toReal_nonneg)
          (Finset.mem_univ (b t))).trans (finite_predictReal_sum_le G P (path t)))
      have hother : (∑ s ∈ Finset.univ.erase (b t), p t s * Q t (a t) s) ≤
          ∑ s ∈ Finset.univ.erase (b t), p t s :=
        Finset.sum_le_sum fun s _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (hQ t (a t) s).2
      have hterm :=
        mul_le_of_le_one_left (mul_nonneg hδ (hbounds (path (t + 1))).1) hpb
      have hnear : 1 - η < p t (b t) := hgood t ht
      linarith only [hother, hterm, hpSum, hnear]
    linarith only [hloss, hchosen]
  -- The tail supremum bounds every continuation in the one-step inequality.
  let S := sSup (V '' Set.Ici T)
  have hS (t : ℕ) (ht : T ≤ t) : V t ≤ S :=
    le_csSup ⟨1, by rintro _ ⟨j, _, rfl⟩; exact (hbounds (path j)).2⟩ ⟨t, ht, rfl⟩
  have hS₀ : 0 ≤ S := (hbounds (path T)).1.trans (hS T le_rfl)
  have hSle : S ≤ δ * S + η + (2 * m) * ε := by
    apply csSup_le (s := V '' Set.Ici T) ⟨V T, T, by simp, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    change T ≤ t at ht
    have hs := mul_le_mul_of_nonneg_left (hS (t + 1) (ht.trans (Nat.le_succ t))) hδ
    linarith only [hupper t ht, hs]
  have hscaledUpper : α * S ≤ η + (2 * m) * ε :=
    (mul_le_mul_of_nonneg_right hdiscount hS₀).trans (by linarith only [hSle])
  have hscaledLower := mul_le_mul_of_nonneg_left (hlower.trans (hS T le_rfl)) hα.le
  have hη' := mul_le_of_le_one_left hη.le hα₁
  have hε' := mul_le_of_le_one_left hε.le hα₁
  have hηeq : 4 * η = α ^ 2 * reward := by dsimp [η]; ring
  have hεeq : ε * (4 * (2 * (m : ℝ) + 1)) = α ^ 2 * reward := by
    exact div_mul_cancel₀ _ (by positivity)
  nlinarith only [hscaledUpper, hscaledLower, hη', hε', hηeq, hεeq, hη]

/-- Task 3A: relativized uniform impossibility for every deterministic oracle `X`.
Large discounts (`δ ≥ δ₁`) come from `task3a_near_one_all` (the Task1b2 marker/replay argument,
relativized; Batch 3 node n11 with its unused `n ≥ 3` and density hypotheses removed), small ones
from `task3a_bounded_discount_gap` (Batch 3 node n2). -/
theorem target : Task3ARelativizedStatement := by
  intro X m n _ _ Index P hcov hself G
  obtain ⟨δ₁, hδ₁, ε₁, hε₁, hnear⟩ := task3a_near_one_all X m n Index P hcov hself G
  obtain ⟨ε₂, hε₂, hbound⟩ := task3a_bounded_discount_gap X m n Index P hcov hself G δ₁ hδ₁
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro δ hδ0 hδ1 π hπ
  by_cases hδ : δ₁ ≤ δ
  · obtain ⟨h, ρ, hρ, hm, he, hv⟩ := hnear δ hδ hδ1 π hπ
    exact ⟨h, ρ, hρ, hm, he, by linarith [min_le_left ε₁ ε₂]⟩
  · obtain ⟨h, ρ, hρ, hm, he, hv⟩ := hbound δ hδ0 (not_le.mp hδ) π hπ
    exact ⟨h, ρ, hρ, hm, he, by linarith [min_le_right ε₁ ε₂]⟩

#print axioms target
