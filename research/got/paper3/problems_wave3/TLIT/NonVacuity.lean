import Library.GrainOfTruth.Games.MovingTarget
import Library.GrainOfTruth.Games.LiteralS2A

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open GrainOfTruth.Games.DetCapCollapse
open GrainOfTruth.Games.MovingTarget

namespace SameO

/-- Abstract same-oracle sampler algebra for a fixed reflective oracle `O` and the row agent `π`
(WHLT v1 at the pinned hash, LEDGER_0 §§2–5). ONLY closure laws of machine semantics are recorded;
no field mentions optimality, ties of `π`, or any conclusion of Theorem 3.3.
* `Mach`: (codes of) probabilistic `O`-machines with binary output — countable (X4 needs a code).
* `prob M h`: completed output probability `λ̄^O_M(1|h)` in `[0,1]`; `Halts M`: halts a.s. on every
  history (then completion = actual output law, C3/X5).
* X2 `mix`: fair-coin mixture; its law is the average WHEN both branches halt a.s.
* `compl`: output complement.
* X1 `queryNot Z q`: query `O(Z, h, q)` once and output the complement of the answer
  (`λ̄_Z(1|h) > q ⇒` answer `1 ⇒` output `0`; `< q ⇒` output `1`; at `= q` unconstrained); proper.
* X6 `hardcode s M`: replay the columns of `s` for `|u| < |s|`, then run `M`.
* `fixInput h M`: ignore the input and run `M` on the hard-coded history `h`.
* D11 `agent`: the same-`O` machine `T_π` with `λ^O_{T_π}(1|h) = π(1|h)` at EVERY history.
* X4/X5 + C3: the completed universal prior `ζ` has measure components and dominates the column
  kernel of every a.s.-halting machine with a positive constant. -/
structure SamplerAlgebra (π : Policy (Fin 2) (Fin 2)) where
  Mach : Type
  mach_countable : Countable Mach
  prob : Mach → History (Fin 2) (Fin 2) → ℝ
  prob_nonneg : ∀ M h, 0 ≤ prob M h
  prob_le_one : ∀ M h, prob M h ≤ 1
  Halts : Mach → Prop
  mix : Mach → Mach → Mach
  mix_halts : ∀ M N, Halts M → Halts N → Halts (mix M N)
  mix_prob : ∀ M N, Halts M → Halts N → ∀ h, prob (mix M N) h = (prob M h + prob N h) / 2
  compl : Mach → Mach
  compl_halts : ∀ M, Halts M → Halts (compl M)
  compl_prob : ∀ M, Halts M → ∀ h, prob (compl M) h = 1 - prob M h
  queryNot : Mach → ℚ → Mach
  queryNot_halts : ∀ Z q, Halts (queryNot Z q)
  queryNot_gt : ∀ Z (q : ℚ) h, (q : ℝ) < prob Z h → prob (queryNot Z q) h = 0
  queryNot_lt : ∀ Z (q : ℚ) h, prob Z h < q → prob (queryNot Z q) h = 1
  hardcode : History (Fin 2) (Fin 2) → Mach → Mach
  hardcode_halts : ∀ s M, Halts M → Halts (hardcode s M)
  hardcode_replay : ∀ (s : History (Fin 2) (Fin 2)) M (u : History (Fin 2) (Fin 2))
    (hu : u.length < s.length),
    prob (hardcode s M) u = if (s.get ⟨u.length, hu⟩).2.observation = 1 then 1 else 0
  hardcode_after : ∀ (s : History (Fin 2) (Fin 2)) M (u : History (Fin 2) (Fin 2)),
    s.length ≤ u.length → prob (hardcode s M) u = prob M u
  fixInput : History (Fin 2) (Fin 2) → Mach → Mach
  fixInput_halts : ∀ h M, Halts M → Halts (fixInput h M)
  fixInput_prob : ∀ h M u, prob (fixInput h M) u = prob M h
  agent : Mach
  agent_halts : Halts agent
  agent_prob : ∀ h, prob agent h = (π h 1).toReal
  Index : Type
  ζ : FiniteSemimeasurePrior 2 2 Index
  ζ_measure : ∀ i, IsMeasureKernel (ζ.kernel i)
  colKernel : Mach → FiniteOpponentSemimeasure 2 2
  colKernel_one : ∀ M h, Halts M → (colKernel M).moveMass h 1 = ENNReal.ofReal (prob M h)
  colKernel_zero : ∀ M h, Halts M → (colKernel M).moveMass h 0 = ENNReal.ofReal (1 - prob M h)
  dom : ∀ M, Halts M → ∃ w : ℝ≥0∞, 0 < w ∧ ∀ h,
    w * matchingPenniesGame.historyMass (colKernel M) h ≤ matchingPenniesGame.evidence ζ h

/-- Global exact optimality of `π` under the algebra's prior (X3 / WHLT Thm 18). -/
def Optimal {π : Policy (Fin 2) (Fin 2)} (S : SamplerAlgebra π) (δ : ℝ) : Prop :=
  ∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
    0 < matchingPenniesGame.evidence S.ζ h →
    matchingPenniesGame.normalizedValue S.ζ ρ δ h ≤ matchingPenniesGame.normalizedValue S.ζ π δ h

/-- `s` is reward-consistent (valid as a hard-coded prefix). -/
def Valid (s : History (Fin 2) (Fin 2)) : Prop :=
  matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp s (fun _ => (0 : Fin 2)))) s = 1

/-- Interior constants samplable by an a.s.-halting same-`O` machine. -/
def SO {π : Policy (Fin 2) (Fin 2)} (S : SamplerAlgebra π) : Set ℝ :=
  {c | 0 < c ∧ c < 1 ∧ ∃ M, S.Halts M ∧ ∀ h, S.prob M h = c}

end SameO

open SameO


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


/-- `TLIT` (Paper 3 continuation, non-vacuity of T at the same-O sampler level). Assuming only KFG, for
every rational `0 ≤ δ < 1` there is a row policy `π` and a same-`O` sampler algebra `S` for `π` under which
`π` is globally exactly optimal (`Optimal S δ`) — so the TSAMP/TEPS hypotheses are jointly satisfiable —
and the instance is the LITERAL one: `π = π_A` for an agent machine `A` of a step reflective oracle `O`
with completion `cr`, and `S.ζ` has the same evidence as the literal universal prior `ζ^O` on every
history. -/
def TLitStatement : Prop :=
  S2FStatement → KFG → ∀ δ : ℚ, 0 ≤ δ → δ < 1 →
    ∃ (O : Query → ℝ) (cr : Code → List Bool → ℝ) (A : Code),
      IsStepReflective O ∧ (∀ T y, Cross O T y (cr T y)) ∧
      ∃ S : SamplerAlgebra (policyOf O A), Optimal S (δ : ℝ) ∧
        ∀ h : Hist, matchingPenniesGame.evidence S.ζ h = matchingPenniesGame.evidence (zeta cr) h

namespace TLitNV
theorem nv_valid_nil : Valid [] := by
  simp [Valid, RewardableZeroCounterGame.historyMass]
theorem nv_enc_nil : enc [] = [] := rfl
end TLitNV
