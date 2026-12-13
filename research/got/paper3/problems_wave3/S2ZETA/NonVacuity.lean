import Library.GrainOfTruth.Games.LiteralS2A
import Library.GrainOfTruth.Games.MatchingPenniesDiscountCountability

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open Paper3.LiteralS2A.LiteralOracle
open Nat.Partrec

namespace LiteralBridgeMP

/-- Step reflective oracle (D3 form, binary alphabet): see S2B. -/
def IsStepReflective (O : Query → ℝ) : Prop :=
  (∀ q : Query, 0 ≤ O q ∧ O q ≤ 1) ∧
  ∀ (T : Code) (x : List Bool), ∃ c : ℝ,
    outProb O T x true ≤ c ∧ c ≤ 1 - outProb O T x false ∧
    ∀ p : ℚ, ((p : ℝ) < c → O (T, x, p) = 1) ∧ (c < p → O (T, x, p) = 0)

/-- `c` is the (unique, S2C) crossing point of `(T, x)`: the completed probability `λ̄^O_T(1|x)`. -/
def Cross (O : Query → ℝ) (T : Code) (x : List Bool) (c : ℝ) : Prop :=
  ∀ p : ℚ, ((p : ℝ) < c → O (T, x, p) = 1) ∧ (c < p → O (T, x, p) = 0)

abbrev Hist := History (Fin 2) (Fin 2)

/-- Binary encoding of a matching-pennies history: per round, the row action bit then the observed
column bit. -/
def enc (h : Hist) : List Bool :=
  h.flatMap fun r => [decide (r.1 = 1), decide (r.2.observation = 1)]

noncomputable def clip (p : ℝ) : ℝ := min 1 (max 0 p)

/-- Bernoulli mass on `Fin 2` with `P(1) = clip p`. -/
noncomputable def bern (p : ℝ) (b : Fin 2) : ℝ≥0∞ :=
  ENNReal.ofReal (if b = 1 then clip p else 1 - clip p)

theorem bern_sum (p : ℝ) : ∑ b, bern p b = 1 := by
  have h1 : clip p ≤ 1 := min_le_left _ _
  have h0 : 0 ≤ clip p := le_min zero_le_one (le_max_left _ _)
  simp only [Fin.sum_univ_two, bern, show (0 : Fin 2) ≠ 1 by decide, ite_false, ite_true]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel, ENNReal.ofReal_one]

/-- Column kernel of environment machine `T` under the completion `cr`: at history `h` the column
plays `1` with probability `λ̄^O_T(1 | enc h)`. -/
noncomputable def machKernel (cr : Code → List Bool → ℝ) (T : Code) : FiniteOpponentSemimeasure 2 2 :=
  ⟨fun h => bern (cr T (enc h)), fun _ => (bern_sum _).le⟩

/-- Prior weight `2^{-(encode T + 1)}`. -/
noncomputable def wt (T : Code) : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ (Encodable.encode T + 1)

theorem geom_half : ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1) = 1 := by
  simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, one_div, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

theorem wt_sum : ∑' T : Code, wt T ≤ 1 :=
  (tsum_comp_le_tsum_of_injective Encodable.encode_injective
    (fun n : ℕ => (1 / 2 : ℝ≥0∞) ^ (n + 1))).trans_eq geom_half

/-- The completed universal prior `ζ^O` over ALL environment machines (literal, machine-built). -/
noncomputable def zeta (cr : Code → List Bool → ℝ) : FiniteSemimeasurePrior 2 2 Code :=
  ⟨machKernel cr, wt, wt_sum⟩

/-- The policy computed by agent machine `A` under `O`: `π_A(1|h) = λ^O_A(1 | enc h)`. -/
noncomputable def policyOf (O : Query → ℝ) (A : Code) : Policy (Fin 2) (Fin 2) :=
  fun h => PMF.ofFintype (bern (outProb O A (enc h) true)) (bern_sum _)

end LiteralBridgeMP
open LiteralBridgeMP

/-- The SINGLE-COMPONENT prior whose only kernel is the completed column kernel `λ̄^O_Q` of one machine
`Q` (WHLT's `ζ = λ̄_Q`, read in the column coordinates), weight `1`. -/
noncomputable def zeta1 (cr : Code → List Bool → ℝ) (Q : Code) : FiniteSemimeasurePrior 2 2 Unit :=
  ⟨fun _ => machKernel cr Q, fun _ => 1, by simp⟩

/-- `S2ZETA` (Paper 3 continuation, S2 as ordered: dominant ζ as ONE machine, single-component prior).
Fix a rational discount `0 ≤ δ < 1`. For every step reflective oracle `O` and completion `cr` there are
machines `Q` (the universal predictor) and `A` (the agent) such that
(i) `Q` halts almost surely on every encoded history of positive mixture evidence;
(ii) the single-component prior `ζ := λ̄^O_Q` has exactly the evidence of the completed mixture
     `Σ_T 2^{-(encode T+1)} λ̄^O_T` at every history (so its conditionals are the Bayes posterior
     predictives — no ratio distortion);
(iii) dominance in single-component form: `2^{-(encode T+1)} · λ̄_T(h) ≤ ζ(h)` for every machine `T`;
(iv) `A` halts almost surely on every encoded history, and `π_A` is globally exactly Bayes-optimal under the
     single-component prior `ζ` at every history of positive evidence. -/
def S2ZetaStatement : Prop :=
  ∀ δ : ℚ, 0 ≤ δ → δ < 1 →
    ∀ O : Query → ℝ, IsStepReflective O →
      ∀ cr : Code → List Bool → ℝ, (∀ T y, Cross O T y (cr T y)) →
        ∃ Q A : Code,
          (∀ h : Hist, 0 < matchingPenniesGame.evidence (zeta cr) h →
            outProb O Q (enc h) true + outProb O Q (enc h) false = 1) ∧
          (∀ h : Hist, matchingPenniesGame.evidence (zeta1 cr Q) h =
            matchingPenniesGame.evidence (zeta cr) h) ∧
          (∀ (T : Code) (h : Hist), wt T * matchingPenniesGame.historyMass (machKernel cr T) h ≤
            matchingPenniesGame.evidence (zeta1 cr Q) h) ∧
          (∀ h : Hist, outProb O A (enc h) true + outProb O A (enc h) false = 1) ∧
          ∀ (h : Hist) (ρ : Policy (Fin 2) (Fin 2)),
            0 < matchingPenniesGame.evidence (zeta1 cr Q) h →
            matchingPenniesGame.normalizedValue (zeta1 cr Q) ρ (δ : ℝ) h ≤
              matchingPenniesGame.normalizedValue (zeta1 cr Q) (policyOf O A) (δ : ℝ) h

namespace S2ZetaNV
theorem nv_enc_nil : enc [] = [] := rfl
theorem nv_wt_pos (T : Code) : 0 < wt T := by
  unfold wt; exact ENNReal.pow_pos (by norm_num) _
end S2ZetaNV
