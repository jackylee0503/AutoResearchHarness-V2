import Library.GrainOfTruth.Games.FiniteGames

namespace GrainOfTruth.Games.LSCUniversalMixture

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

/-- Preprocessor self-dominance of a stochastic opponent semimeasure mixture `P`. -/
def PreprocessorSelfDominating {m n : ℕ} {Index : Type}
    (P : FiniteSemimeasurePrior m n Index) : Prop :=
  ∀ f : EncodedHistory (Fin m) (Fin n) → EncodedHistory (Fin m) (Fin n),
    _root_.Computable f →
    ∃ (c : ℝ) (emb : Index → Index),
      0 < c ∧ Function.Injective emb ∧
        ∀ i : Index,
          ENNReal.ofReal c * P.weight i ≤ P.weight (emb i) ∧
          P.kernel (emb i) = wrapKernel f (P.kernel i)

/-- A stochastic opponent semimeasure `ν` is lower-semicomputable (l.s.c.) if its move masses
are the supremum of a computable monotone nonnegative rational approximation sequence. -/
def IsLSCOpponentSemimeasure {m n : ℕ} (ν : FiniteOpponentSemimeasure m n) : Prop :=
  ∃ approx : EncodedHistory (Fin m) (Fin n) × Fin n × ℕ → RationalCode,
    _root_.Computable approx ∧
    (∀ u b t, 0 ≤ (approx (u, b, t)).value) ∧
    (∀ u b t, (approx (u, b, t)).value ≤ (approx (u, b, t + 1)).value) ∧
    ∀ h b, ν.moveMass h b = ⨆ t : ℕ, ENNReal.ofReal ((approx (h.encode, b, t)).value : ℝ)

/-- Every lower-semicomputable stochastic opponent semimeasure appears in `P` with
strictly positive prior weight. -/
def CoversLSCOpponents {m n : ℕ} {Index : Type}
    (P : FiniteSemimeasurePrior m n Index) : Prop :=
  ∀ ν : FiniteOpponentSemimeasure m n,
    IsLSCOpponentSemimeasure ν →
    ∃ i : Index, 0 < P.weight i ∧ P.kernel i = ν

/-- Task 1b + 2 Bridge (Universal l.s.c. Stochastic Mixture Existence — closes H1 & H2):
For every finite game dimensions `m, n ≥ 1`, there exists a countable mixture prior `P`
(indexed by `List Bool`) over stochastic opponent semimeasures that:
1. Covers ALL lower-semicomputable stochastic opponent semimeasures (`CoversLSCOpponents P`),
2. Covers all computable pure opponents (`CoversComputablePureOpponents P`), and
3. Is self-dominating under all computable history preprocessors (`PreprocessorSelfDominating P`).

Combined with `Task1b2Statement` (P1), this establishes uniform impossibility for the full
universal mixture `ξ_lsc` over all lower-semicomputable stochastic opponents. -/
def LSCUniversalMixtureBridgeStatement : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n],
    ∃ P : FiniteSemimeasurePrior m n (List Bool),
      CoversLSCOpponents P ∧
      CoversComputablePureOpponents P ∧
      PreprocessorSelfDominating P

namespace Aux_target

open Nat.Partrec (Code)

variable {m n : ℕ}

private noncomputable def run {α β : Type} [Encodable α] [Encodable β]
    (c : Code) (x : α) (fallback : β) : β := by
  classical
  exact ((c.eval (Encodable.encode x)).bind
    (fun k => (Encodable.decode (α := β) k : Part β))).getOrElse fallback

private theorem exists_run {α β : Type} [Primcodable α] [Primcodable β]
    (f : α → β) (hf : Computable f) :
    ∃ c : Code, ∀ x fallback, run c x fallback = f x := by
  unfold Computable Partrec at hf
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf
  refine ⟨c, fun x fallback => ?_⟩
  simp [run, hc, Encodable.encodek, Part.getOrElse]

private noncomputable def rawVal (c : Code) (h : History (Fin m) (Fin n))
    (t : ℕ) (b : Fin n) : ℝ≥0∞ :=
  ENNReal.ofReal (RationalCode.value (run c (h.encode, b, t) (0, 0)) : ℝ)

private noncomputable def safeVal (c : Code) (h : History (Fin m) (Fin n)) :
    ℕ → Fin n → ℝ≥0∞
  | 0 => 0
  | t + 1 => by
    classical
    let next : Fin n → ℝ≥0∞ := fun b => max (safeVal c h t b) (rawVal c h t b)
    exact if ∑ b, next b ≤ 1 then next else safeVal c h t

private theorem safeVal_mono (c : Code) (h : History (Fin m) (Fin n)) :
    Monotone (safeVal c h) := by
  apply monotone_nat_of_le_succ
  intro t b
  rw [safeVal]
  split <;> simp

private theorem safeVal_sum_le (c : Code) (h : History (Fin m) (Fin n)) (t : ℕ) :
    ∑ b, safeVal c h t b ≤ 1 := by
  induction t with
  | zero => simp [safeVal]
  | succ t ih =>
    rw [safeVal]
    split <;> assumption

private noncomputable def lscKernel (c : Code) : FiniteOpponentSemimeasure m n where
  moveMass h b := ⨆ t, safeVal c h t b
  mass_le_one h := by
    rw [← tsum_fintype (L := SummationFilter.unconditional (Fin n))]
    rw [ChronologicalPrior.tsum_iSup_of_monotone _ (safeVal_mono c h)]
    exact iSup_le fun t => by simpa only [tsum_fintype] using safeVal_sum_le c h t

private theorem kernel_eq_of_moveMass {K L : FiniteOpponentSemimeasure m n}
    (h : ∀ u b, K.moveMass u b = L.moveMass u b) : K = L := by
  cases K
  cases L
  cases funext (fun u => funext (h u))
  rfl

private theorem exists_lscKernel (ν : FiniteOpponentSemimeasure m n)
    (hν : IsLSCOpponentSemimeasure ν) :
    ∃ c : Code, lscKernel c = ν := by
  obtain ⟨approx, ha, _, hmono, hsup⟩ := hν
  obtain ⟨c, hc⟩ := exists_run approx ha
  have hraw h t b :
      rawVal c h t b = ENNReal.ofReal ((approx (h.encode, b, t)).value : ℝ) := by
    rw [rawVal, hc]
  have hstep (h : History (Fin m) (Fin n)) t b : rawVal c h t b ≤ rawVal c h (t + 1) b := by
    rw [hraw, hraw]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hmono h.encode b t)
  have hsum (h : History (Fin m) (Fin n)) t : ∑ b, rawVal c h t b ≤ 1 := by
    refine (Finset.sum_le_sum fun b _ => ?_).trans (ν.mass_le_one h)
    rw [hraw, hsup]
    exact le_iSup (fun s => ENNReal.ofReal ((approx (h.encode, b, s)).value : ℝ)) t
  have hsafe (h : History (Fin m) (Fin n)) t : safeVal c h (t + 1) = rawVal c h t := by
    induction t with
    | zero => simp [safeVal, hsum]
    | succ t ih =>
      have hnext : (fun b => max (safeVal c h (t + 1) b) (rawVal c h (t + 1) b)) =
          rawVal c h (t + 1) := by
        funext b
        rw [ih, max_eq_right (hstep h t b)]
      rw [safeVal, hnext, ite_eq_left (hsum h (t + 1))]
  refine ⟨c, kernel_eq_of_moveMass fun h b => ?_⟩
  change (⨆ t, safeVal c h t b) = ν.moveMass h b
  rw [hsup]
  refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun t => ?_)
  · cases t with
    | zero => simp [safeVal]
    | succ t =>
      rw [hsafe, hraw]
      exact le_iSup (fun s => ENNReal.ofReal ((approx (h.encode, b, s)).value : ℝ)) t
  · rw [← hraw, ← hsafe]
    exact le_iSup (fun s => safeVal c h s b) (t + 1)

private theorem pure_is_lsc (move : Enc m n → Fin n) (hm : Computable move) :
    IsLSCOpponentSemimeasure (ofPureOpponent (fun h => move h.encode)) := by
  let approx : Enc m n × Fin n × ℕ → RationalCode :=
    fun x => if x.2.1 = move x.1 then (1, 0) else (0, 0)
  have heq : Computable (fun x : Enc m n × Fin n × ℕ => decide (x.2.1 = move x.1)) :=
    (Primrec₂.to_comp Primrec.eq.decide).comp (Computable.fst.comp Computable.snd)
      (hm.comp Computable.fst)
  refine ⟨approx, ?_, ?_, fun _ _ _ => le_rfl, ?_⟩
  · exact (Primrec.cond Primrec.id (Primrec.const (1, 0)) (Primrec.const (0, 0))).to_comp.comp
      heq |>.of_eq (fun x => by simp [approx])
  · intro u b t
    by_cases h : b = move u <;> norm_num [approx, h, RationalCode.value]
  · intro h b
    by_cases hb : b = move h.encode <;>
      norm_num [ofPureOpponent, approx, hb, RationalCode.value]

private def natToBits (k : ℕ) : List Bool :=
  List.replicate k true ++ [false]

private def splitUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: p => some (0, p)
  | true :: p => (splitUnary p).map fun (k, rest) => (k + 1, rest)

private theorem splitUnary_bits (k : ℕ) (p : List Bool) :
    splitUnary (natToBits k ++ p) = some (k, p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change splitUnary (true :: (natToBits k ++ p)) = some (k + 1, p)
    rw [splitUnary, ih]
    rfl

private theorem splitUnary_sound {p : List Bool} {k : ℕ} {rest : List Bool}
    (h : splitUnary p = some (k, rest)) : p = natToBits k ++ rest := by
  induction p generalizing k rest with
  | nil => simp [splitUnary] at h
  | cons b p ih =>
    cases b with
    | false =>
      simp only [splitUnary, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | true =>
      cases hs : splitUnary p with
      | none => simp [splitUnary, hs] at h
      | some x =>
        obtain ⟨j, tail⟩ := x
        simp only [splitUnary, hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [ih hs]
        simp [natToBits, List.replicate_succ]

private theorem unary_append_eq {k j : ℕ} {p q : List Bool}
    (h : natToBits k ++ p = natToBits j ++ q) : k = j ∧ p = q := by
  simpa only [splitUnary_bits, Option.some.injEq, Prod.mk.injEq] using congrArg splitUnary h

private def baseBits (k : ℕ) : List Bool := false :: natToBits k

private def wrapBits (k : ℕ) : List Bool := true :: natToBits k

private inductive Valid : List Bool → Prop
  | base (k : ℕ) : Valid (baseBits k)
  | wrap (k : ℕ) {p : List Bool} : Valid p → Valid (wrapBits k ++ p)

private theorem valid_wrap_iff {k : ℕ} {p : List Bool} :
    Valid (wrapBits k ++ p) ↔ Valid p := by
  refine ⟨?_, Valid.wrap k⟩
  generalize he : wrapBits k ++ p = q
  intro h
  cases h with
  | base j => simp [baseBits, wrapBits] at he
  | @wrap j q hq =>
    have ht := unary_append_eq (List.cons.inj he).2
    exact ht.2.symm ▸ hq

private theorem valid_prefix_free {p q : List Bool} (hp : Valid p) (hq : Valid q)
    (h : p <+: q) : p = q := by
  induction hp generalizing q with
  | base k =>
    obtain ⟨s, hs⟩ := h
    cases hq with
    | base j =>
      have he := unary_append_eq (q := []) (by simpa [baseBits] using (List.cons.inj hs).2)
      simp [baseBits, he.1]
    | wrap j hq => simp [baseBits, wrapBits] at hs
  | @wrap k p hp ih =>
    obtain ⟨s, hs⟩ := h
    cases hq with
    | base j => simp [baseBits, wrapBits] at hs
    | @wrap j q hq =>
      have he := unary_append_eq (p := p ++ s) (q := q)
        (by simpa [List.append_assoc] using (List.cons.inj hs).2)
      rw [he.1, ih hq ⟨s, he.2⟩]

private def zeroKernel : FiniteOpponentSemimeasure m n where
  moveMass _ _ := 0
  mass_le_one _ := by simp

private theorem wrap_zero (f : Enc m n → Enc m n) :
    wrapKernel f zeroKernel = zeroKernel :=
  kernel_eq_of_moveMass fun _ _ => rfl

private noncomputable def evalKernel : List Bool → Option (FiniteOpponentSemimeasure m n)
  | [] => none
  | false :: p => do
    let (k, rest) ← splitUnary p
    if rest.isEmpty then
      (Encodable.decode (α := Code) k).map (fun c => lscKernel c)
    else none
  | true :: p =>
    match _hs : splitUnary p with
    | none => none
    | some (k, rest) => do
      let c ← Encodable.decode (α := Code) k
      let K ← evalKernel rest
      pure (wrapKernel (fun u => run c u u) K)
termination_by p => p.length
decreasing_by
  have he := congrArg List.length (splitUnary_sound _hs)
  simp only [List.length_append, List.length_cons] at he ⊢
  omega

private def dom : Set (List Bool) := {p | Valid p}

private theorem dom_total : ∑' p, prefixWeight dom p ≤ 1 := by
  change ∑' p, Games.UTM.solomonoffWeight dom p ≤ 1
  rw [tsum_eq_iSup_sum]
  exact iSup_le (Games.UTM.prefixFree_finset_sum_le_one dom
    (fun _ hp _ hq h => valid_prefix_free hp hq h))

private noncomputable def prior (m n : ℕ) : FiniteSemimeasurePrior m n (List Bool) where
  kernel p := (evalKernel p).getD zeroKernel
  weight := prefixWeight dom
  total_le_one := dom_total

private theorem prior_covers_lsc : CoversLSCOpponents (prior m n) := by
  intro ν hν
  obtain ⟨c, hc⟩ := exists_lscKernel ν hν
  have hd : baseBits (Encodable.encode c) ∈ dom := Valid.base _
  refine ⟨baseBits (Encodable.encode c), ?_, ?_⟩
  · simp [prior, prefixWeight, hd, ENNReal.inv_pos]
  · change (evalKernel (baseBits (Encodable.encode c))).getD zeroKernel = ν
    rw [baseBits, evalKernel, ← List.append_nil (natToBits (Encodable.encode c)),
      splitUnary_bits]
    simp [hc]

private theorem prior_wrap (f : Enc m n → Enc m n) (hf : Computable f) :
    ∃ (c : ℝ) (emb : List Bool → List Bool),
      0 < c ∧ Function.Injective emb ∧
        ∀ p : List Bool,
          ENNReal.ofReal c * (prior m n).weight p ≤ (prior m n).weight (emb p) ∧
          (prior m n).kernel (emb p) = wrapKernel f ((prior m n).kernel p) := by
  obtain ⟨c, hc⟩ := exists_run f hf
  let k := Encodable.encode c
  let q := wrapBits k
  refine ⟨((2 : ℝ)⁻¹) ^ q.length, fun p => q ++ p, by positivity,
    List.append_right_injective q, fun p => ⟨?_, ?_⟩⟩
  · have hd : q ++ p ∈ dom ↔ p ∈ dom := valid_wrap_iff
    by_cases hp : p ∈ dom
    · simp only [prior, prefixWeight, hp, hd.mpr hp, ite_true, List.length_append]
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat, ← ENNReal.inv_pow, pow_add, ENNReal.mul_inv] <;> simp
    · simp [prior, prefixWeight, hp]
  · have hfun : (fun u => run c u u) = f := funext fun u => hc u u
    change (evalKernel (true :: (natToBits k ++ p))).getD zeroKernel =
      wrapKernel f ((evalKernel p).getD zeroKernel)
    rw [evalKernel, splitUnary_bits]
    simp only [k, Encodable.encodek]
    cases evalKernel p <;> simp [hfun, wrap_zero]

end Aux_target

theorem target : LSCUniversalMixtureBridgeStatement := by
  intro m n _ _
  refine ⟨Aux_target.prior m n, Aux_target.prior_covers_lsc, ?_, Aux_target.prior_wrap⟩
  intro move hm
  exact Aux_target.prior_covers_lsc _ (Aux_target.pure_is_lsc move hm)

end GrainOfTruth.Games.LSCUniversalMixture
