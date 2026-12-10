import Library.GrainOfTruth.Games.Task1b2
import Library.GrainOfTruth.Games.LSCUniversalMixture

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite

namespace GrainOfTruth.Games.UniversalLSC

abbrev IsLSCOpponentSemimeasure :=
  @GrainOfTruth.Games.LSCUniversalMixture.IsLSCOpponentSemimeasure

abbrev CoversLSCOpponents :=
  @GrainOfTruth.Games.LSCUniversalMixture.CoversLSCOpponents

abbrev CoversComputablePureOpponents :=
  @GrainOfTruth.Games.LSCUniversalMixture.CoversComputablePureOpponents

abbrev PreprocessorSelfDominating :=
  @GrainOfTruth.Games.LSCUniversalMixture.PreprocessorSelfDominating

/-- End-to-End H1 + H2 Theorem (Universal Conditional-l.s.c. Stochastic Mixture Impossibility):
For every finite game dimensions `m, n ≥ 1`, there exists a countable mixture prior
`P : FiniteSemimeasurePrior m n (List Bool)` covering ALL conditional lower-semicomputable
stochastic opponent semimeasures (hence all computable deterministic opponents as well) and
self-dominating under all computable history preprocessors, such that for every
`RewardableZeroCounterGame m n`, no computable (possibly randomized) policy `π` can be
uniformly `ε`-Bayes-optimal across reachable histories, with a margin `ε > 0` independent
of both the discount factor `δ ∈ [0, 1)` and `π`. -/
def UniversalLSCImpossibilityStatement : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n],
    ∃ P : FiniteSemimeasurePrior m n (List Bool),
      CoversLSCOpponents P ∧
      CoversComputablePureOpponents P ∧
      PreprocessorSelfDominating P ∧
      ∀ G : RewardableZeroCounterGame m n,
        ∃ ε : ℝ, 0 < ε ∧
          ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
            ∀ π : Policy (Fin m) (Fin n), π.Computable →
              ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
                ρ.Computable ∧
                0 < π.historyMass h ∧ 0 < G.evidence P h ∧
                G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h

/-- Composes Batch 2 `P2` (`LSCUniversalMixture.target`) and `P1` (`Task1b2.target`)
end-to-end into `UniversalLSCImpossibilityStatement`. -/
theorem universal_lsc_stochastic_impossibility : UniversalLSCImpossibilityStatement := by
  intro m n _ _
  obtain ⟨P, hLSC, hPure, hSelfDom⟩ :=
    GrainOfTruth.Games.LSCUniversalMixture.target m n
  refine ⟨P, hLSC, hPure, hSelfDom, ?_⟩
  exact GrainOfTruth.Games.Task1b2.target m n (List Bool) P hPure hSelfDom

private noncomputable def uniformStochasticRPS : FiniteOpponentSemimeasure 3 3 where
  moveMass _ _ := (3 : ℝ≥0∞)⁻¹
  mass_le_one _ := by
    simp only [Fin.sum_univ_three]
    have h3 : (3 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
    have h33 : (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨h3, h3⟩
    rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨h33, h3⟩) (by simp)]
    rw [ENNReal.toReal_add h33 h3, ENNReal.toReal_add h3 h3]
    norm_num

private lemma uniformStochasticRPS_is_lsc : IsLSCOpponentSemimeasure uniformStochasticRPS := by
  refine ⟨fun _ => RationalCode.encode (1 / 3 : ℚ), Computable.const _, ?_, ?_, ?_⟩
  · intro _ _ _
    rw [RationalCode.value_encode]
    norm_num
  · intro _ _ _
    exact le_rfl
  · intro h b
    simp only [uniformStochasticRPS, RationalCode.value_encode, ciSup_const]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) ENNReal.ofReal_ne_top]
    rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num

/-- Non-vacuity and computability sharpness for the End-to-End `ξ_lsc` impossibility theorem:
the universal mixture `P` on `3 × 3` RPS gives positive weight to a genuinely stochastic
opponent (`0 < moveMass < 1`), fails for all computable policies uniformly in `δ`, yet admits
an exact (non-computable) Bayes-optimal policy `πStar` for every `δ ∈ [0, 1)`. -/
theorem universal_lsc_non_vacuity_and_sharpness :
    ∃ P : FiniteSemimeasurePrior 3 3 (List Bool),
      CoversLSCOpponents P ∧
      (∃ (i : List Bool) (h : History (Fin 3) (Fin 3)) (b : Fin 3),
        0 < P.weight i ∧
        0 < (P.kernel i).moveMass h b ∧
        (P.kernel i).moveMass h b < 1) ∧
      (∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        ∃ πStar : Policy (Fin 3) (Fin 3),
          ∀ (h : History (Fin 3) (Fin 3)) (ρ : Policy (Fin 3) (Fin 3)),
            rpsGame.normalizedValue P ρ δ h ≤ rpsGame.normalizedValue P πStar δ h) ∧
      (∃ ε : ℝ, 0 < ε ∧
        ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
          ∀ π : Policy (Fin 3) (Fin 3), π.Computable →
            ∃ (h : History (Fin 3) (Fin 3)) (ρ : Policy (Fin 3) (Fin 3)),
              ρ.Computable ∧
              0 < π.historyMass h ∧ 0 < rpsGame.evidence P h ∧
              rpsGame.normalizedValue P π δ h + ε < rpsGame.normalizedValue P ρ δ h) := by
  obtain ⟨P, hLSC, _, _, hImp⟩ := universal_lsc_stochastic_impossibility 3 3
  obtain ⟨i, hwi, hki⟩ := hLSC uniformStochasticRPS uniformStochasticRPS_is_lsc
  refine ⟨P, hLSC, ?_, ?_, hImp rpsGame⟩
  · refine ⟨i, [], 0, hwi, ?_, ?_⟩
    · simp [hki, uniformStochasticRPS]
    · simp only [hki, uniformStochasticRPS]
      rw [← ENNReal.toReal_lt_toReal (by simp) (by simp)]
      norm_num
  · intro δ hδ hδ1
    exact exists_exact_bayes_optimal rpsGame P δ hδ hδ1

end GrainOfTruth.Games.UniversalLSC
