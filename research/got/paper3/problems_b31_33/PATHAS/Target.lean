import Library.GrainOfTruth.Games.ActualPlaySharp
import Library.GrainOfTruth.Games.FairResponse
import Library.GrainOfTruth.Games.EqualityBoundary
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

open scoped ENNReal BigOperators Topology
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open MeasureTheory ProbabilityTheory Finset Filter

namespace PathAS

/-- One round of matching pennies on the path space: (row action, column action). -/
abbrev Rd : Type := Fin 2 × Fin 2

/-- The column player as a PMF policy, read as a (measure) opponent kernel. -/
noncomputable def kernelOfPMF (σ : Policy (Fin 2) (Fin 2)) : FiniteOpponentSemimeasure 2 2 where
  moveMass h b := σ h b
  mass_le_one h := by
    have h1 := PMF.tsum_coe (σ h)
    rw [tsum_fintype] at h1
    exact h1.le

/-- History of the first `n` rounds of a trajectory `ω`. Coordinate `0` is a dummy start point;
round `j` (0-based) is coordinate `j + 1`. Percepts are the matching-pennies percepts, so every
such history is reward-consistent. -/
noncomputable def histOf (ω : ℕ → Rd) (n : ℕ) : History (Fin 2) (Fin 2) :=
  List.ofFn (fun j : Fin n => ((ω (j.val + 1)).1,
    matchingPenniesGame.percept (ω (j.val + 1)).1 (ω (j.val + 1)).2))

/-- The same history read off a finite trajectory `x₀, …, xₙ`. -/
noncomputable def histFin (n : ℕ) (x : Π _ : Iic n, Rd) : History (Fin 2) (Fin 2) :=
  List.ofFn (fun j : Fin n =>
    let r := x ⟨j.val + 1, Finset.mem_Iic.mpr (by omega)⟩
    (r.1, matchingPenniesGame.percept r.1 r.2))

/-- Joint law of one round after history `h`: row `a ~ π(·|h)`, column `b ~ σ(·|h)`,
independent (simultaneous moves). -/
noncomputable def stepLaw (π σ : Policy (Fin 2) (Fin 2)) (h : History (Fin 2) (Fin 2)) : PMF Rd :=
  (π h).bind fun a => (σ h).map fun b => (a, b)

/-- Transition kernel from the first `n + 1` coordinates to coordinate `n + 1`. -/
noncomputable def stepKernel (π σ : Policy (Fin 2) (Fin 2)) (n : ℕ) :
    Kernel (Π _ : Iic n, Rd) Rd :=
  Kernel.ofFunOfCountable fun x => (stepLaw π σ (histFin n x)).toMeasure

instance (π σ : Policy (Fin 2) (Fin 2)) (n : ℕ) : IsMarkovKernel (stepKernel π σ n) :=
  ⟨fun x => by
    simp only [stepKernel, Kernel.ofFunOfCountable, Kernel.coe_mk]
    infer_instance⟩

/-- Law of the infinite play of `π` (row) against `σ` (column) — Ionescu-Tulcea. -/
noncomputable def pathMeasure (π σ : Policy (Fin 2) (Fin 2)) : Measure (ℕ → Rd) :=
  Kernel.trajMeasure (X := fun _ => Rd) (Measure.dirac ((0 : Fin 2), (0 : Fin 2))) (stepKernel π σ)


/-- `PATHAS` (Paper 3 continuation, Q4 path-measure corollaries). Matching pennies; row policy `π`,
column PMF policy `σ` (true opponent `ν = kernelOfPMF σ`, a measure kernel by construction), measure
prior `P` dominating `ν` with constant `w`, `ν` the threshold-`1/2` opponent of `π`, `0 ≤ δ < 1`,
`π` on-path `ε`-Bayes-optimal under `P`, `b = 1 − δ`. Under the Ionescu-Tulcea law of actual play:
(a) Cor 4.2: if `ε < b/2`, almost surely only finitely many rounds are non-ties (`π(1|H_n) ≠ 1/2`);
(b) F, every `ε`: almost surely `[b·|σ(1|H_n) − 1/2| − ε]_+ → 0`;
(c) F at `ε = 0`: almost surely `σ(1|H_n) → 1/2`;
(d) E1+ at the boundary `ε = b/2`: almost surely `π(1|H_n) → 1/2`.
(Convergence, NOT eventual exact equality, in (b)–(d).) -/
def PathASStatement : Prop :=
  ∀ (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (π σ : Policy (Fin 2) (Fin 2))
    (w : ℝ≥0∞) (δ ε : ℝ),
    (∀ i, IsMeasureKernel (P.kernel i)) →
    DominatesKernelGame matchingPenniesGame P (kernelOfPMF σ) w →
    GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf π (kernelOfPMF σ) →
    0 ≤ δ → δ < 1 →
    EpsOptimalOnPathGame matchingPenniesGame P δ ε π →
    (ε < (1 - δ) / 2 → ∀ᵐ ω ∂(pathMeasure π σ),
        {n : ℕ | (π (histOf ω n) 1).toReal ≠ 1 / 2}.Finite) ∧
    (∀ᵐ ω ∂(pathMeasure π σ), Tendsto
        (fun n => max 0 ((1 - δ) * |(σ (histOf ω n) 1).toReal - 1 / 2| - ε)) atTop (𝓝 0)) ∧
    (ε = 0 → ∀ᵐ ω ∂(pathMeasure π σ),
        Tendsto (fun n => (σ (histOf ω n) 1).toReal) atTop (𝓝 (1 / 2))) ∧
    (ε = (1 - δ) / 2 → ∀ᵐ ω ∂(pathMeasure π σ),
        Tendsto (fun n => (π (histOf ω n) 1).toReal) atTop (𝓝 (1 / 2)))

end PathAS

open PathAS

theorem target : PathASStatement := sorry
