import Library.GrainOfTruth.Games.OracleConditional

namespace GrainOfTruth.Games.OracleConditional
open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open GrainOfTruth.Games.OracleLayer

/-- Same as `OLCondStatement` but with `0 ≤ δ` instead of `0 < δ`. -/
def OLCondStatementNonneg : Prop :=
  ∀ (π : Policy (Fin 2) (Fin 2)) (S : ThresholdSemantics π) (δ : ℝ),
    0 ≤ δ → δ < 1 → GloballyOptimal S δ →
    (∀ (s : History (Fin 2) (Fin 2)) (t : ℚ),
      matchingPenniesGame.historyMass (S.thr s t) s = 1 → 0 < t → t < 1 →
      ∃ h : History (Fin 2) (Fin 2), s <+: h ∧ (π h 1).toReal = t) ∧
    (∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame (S.thr [] (1 / 2)) π
        ({h | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) k [] ≤
      Real.log (1 / (S.wt [] (1 / 2)).toReal) * ((1 - δ) ^ 2 + 1 / (1 - δ) ^ 2) /
        ((1 - δ) / 2) ^ 2)


theorem oracle_conditional_nonneg : OLCondStatementNonneg := by
  intro π S δ hδ0 hδ1 hopt
  have hopt_zero (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2))
      (he : 0 < matchingPenniesGame.evidence S.ζ h) :
      matchingPenniesGame.normalizedValue S.ζ ρ δ h ≤
        matchingPenniesGame.normalizedValue S.ζ π δ h + 0 := by
    simpa only [add_zero] using hopt h ρ he
  constructor
  · intro s t hs ht0 ht1
    have ht0' : 0 < (t : ℝ) := by exact_mod_cast ht0
    have ht1' : (t : ℝ) < 1 := by exact_mod_cast ht1
    have hgap : 0 < (1 - max (t : ℝ) (1 - t)) / 4 :=
      div_pos (sub_pos.mpr (max_lt_iff.mpr ⟨ht1', by linarith⟩)) (by norm_num)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hgap hδ1
    have htail : δ ^ (n + 1) ≤ ((1 - max (t : ℝ) (1 - t)) - 0) / 4 := by
      rw [pow_succ, sub_zero]
      exact (mul_le_of_le_one_right (pow_nonneg hδ0 _) hδ1.le).trans hn.le
    obtain ⟨h, hsh, _, htie⟩ :=
      GrainOfTruth.Games.ForcedMixing.forced_mixing S.Index S.ζ π s (t : ℝ) δ 0
        (S.wt s t) (n + 1) S.ζ_measure le_rfl ht0' (by simpa only [sub_zero] using ht1')
        hδ0 hδ1 (Nat.succ_pos n) htail hopt_zero
        (Aux_target.replay_historyMass_one S s t hs) (S.wt_pos s t)
        (fun u hsu _ hu hne => by
          have hmass := Aux_target.threshold_historyMass_one S s t u hsu hu hne
          simpa only [hmass, mul_one] using S.dom s t u)
    exact ⟨h, hsh, htie⟩
  · have hhalf : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    have hthreshold :
        GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf π (S.thr [] (1 / 2)) := by
      intro h
      constructor
      · intro hh
        exact S.thr_above [] (1 / 2) h (Nat.zero_le _) (by rwa [hhalf])
      · intro hh
        exact S.thr_below [] (1 / 2) h (Nat.zero_le _) (by rwa [hhalf])
    have hgap : 0 < (1 - δ) / 2 := div_pos (sub_pos.mpr hδ1) (by norm_num)
    simpa only [sub_zero] using
      GrainOfTruth.Games.ActualPlayTie.actual_play_tie S.Index S.ζ (S.thr [] (1 / 2))
        π (S.wt [] (1 / 2)) δ 0 (S.thr_measure [] (1 / 2)) S.ζ_measure
        ⟨S.wt_pos [] (1 / 2), S.dom [] (1 / 2)⟩ hthreshold hδ0 hδ1 hgap
        (fun h ρ _ he => hopt_zero h ρ he)


#print axioms oracle_conditional_nonneg
end GrainOfTruth.Games.OracleConditional
