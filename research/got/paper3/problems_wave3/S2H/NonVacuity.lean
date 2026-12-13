import Library.GrainOfTruth.Games.LiteralS2A
import Library.GrainOfTruth.Games.OracleConditional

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
open GrainOfTruth.Games.OracleLayer
open GrainOfTruth.Games.OracleConditional

/-- The literal oracle bridge `LB(δ)` (matching pennies): a reflective oracle `O` (also in step form),
its completion `cr`, an agent machine `A` (halting a.s. on every encoded history), and threshold
machines `M_{s,t}` (genuine codes) whose machine kernels satisfy the threshold-opponent laws against
`π_A` — replay `s`, then play `1` surely where `π_A(1|u) < t` and `0` surely where `π_A(1|u) > t` —
with `π_A` globally exactly Bayes-optimal under the literal completed universal prior `ζ^O` over ALL
environment machines. -/
def LitBridge (δ : ℚ) : Prop :=
  ∃ O : Query → ℝ, IsReflective O ∧ IsStepReflective O ∧
  ∃ cr : Code → List Bool → ℝ, (∀ T y, Cross O T y (cr T y)) ∧
  ∃ (A : Code) (M : Hist → ℚ → Code),
    (∀ h : Hist, outProb O A (enc h) true + outProb O A (enc h) false = 1) ∧
    (∀ (s : Hist) (t : ℚ) (u : Hist) (hu : u.length < s.length) (b : Fin 2),
      (machKernel cr (M s t)).moveMass u b =
        if b = (s.get ⟨u.length, hu⟩).2.observation then 1 else 0) ∧
    (∀ (s : Hist) (t : ℚ) (u : Hist), s.length ≤ u.length →
      (policyOf O A u 1).toReal < t → (machKernel cr (M s t)).moveMass u 1 = 1) ∧
    (∀ (s : Hist) (t : ℚ) (u : Hist), s.length ≤ u.length →
      (t : ℝ) < (policyOf O A u 1).toReal → (machKernel cr (M s t)).moveMass u 0 = 1) ∧
    ∀ (h : Hist) (ρ : Policy (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.evidence (zeta cr) h →
      matchingPenniesGame.normalizedValue (zeta cr) ρ (δ : ℝ) h ≤
        matchingPenniesGame.normalizedValue (zeta cr) (policyOf O A) (δ : ℝ) h

/-- `S2F` (Paper 3 continuation, S2 steps 6–7: policy compilation + Bellman optimality, literal
machine level, matching pennies). Fix a rational discount `0 ≤ δ < 1`. For EVERY step reflective
oracle `O` and its completion `cr` (crossing points, unique by S2C), there is an agent machine `A`
(a genuine `Nat.Partrec.Code` oracle program) that halts almost surely on every encoded history and
whose policy `π_A(1|h) = λ^O_A(1 | enc h)` is globally exactly Bayes-optimal under the literal
completed universal prior `ζ^O = Σ_T 2^{-(encode T+1)} λ̄^O_T` over ALL environment machines, at every
history of positive `ζ^O`-evidence. (WHLT Thm 18 in this setting.) -/
def S2FStatement : Prop :=
  ∀ δ : ℚ, 0 ≤ δ → δ < 1 →
    ∀ O : Query → ℝ, IsStepReflective O →
      ∀ cr : Code → List Bool → ℝ, (∀ T y, Cross O T y (cr T y)) →
        ∃ A : Code,
          (∀ h : Hist, outProb O A (enc h) true + outProb O A (enc h) false = 1) ∧
          ∀ (h : Hist) (ρ : Policy (Fin 2) (Fin 2)),
            0 < matchingPenniesGame.evidence (zeta cr) h →
            matchingPenniesGame.normalizedValue (zeta cr) ρ (δ : ℝ) h ≤
              matchingPenniesGame.normalizedValue (zeta cr) (policyOf O A) (δ : ℝ) h


/-- `S2H` (Paper 3 continuation, S2 final step: the literal bridge). Assuming only KFG, for every
rational `0 ≤ δ < 1` the literal bridge holds, and it implies the semantic `ReflectiveBridge δ` used by
the conditional headlines (the threshold semantics being built from the machine kernels). -/
def S2HStatement : Prop :=
  S2FStatement → KFG → ∀ δ : ℚ, 0 ≤ δ → δ < 1 → LitBridge δ ∧ ReflectiveBridge (δ : ℝ)

namespace S2HNV
theorem nv_enc_nil : enc [] = [] := rfl
theorem nv_wt_pos (T : Code) : 0 < wt T := by
  unfold wt; exact ENNReal.pow_pos (by norm_num) _
end S2HNV
