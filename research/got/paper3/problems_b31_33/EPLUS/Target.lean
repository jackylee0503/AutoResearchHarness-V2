import Library.GrainOfTruth.Games.ActualPlaySharp

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability

/-- Expected number of non-tie rounds (`π(1|h) ≠ 1/2`) among the first `k` rounds of actual play. -/
noncomputable def ntCount (ν : FiniteOpponentSemimeasure 2 2) (π : Policy (Fin 2) (Fin 2))
    (k : ℕ) : ℝ :=
  GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame ν π
    ({h | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) k []

/-- `EPLUS` (Paper 3 continuation, target E+, optional strengthening of E2). At the boundary
`ε = (1 − δ)/2`, for every `0 ≤ δ < 1` and `0 < w < 1` there is an instance of all of Theorem 4.1's
hypotheses (point measure prior `δ_μ`, `μ` and `π` with full support, `ν` the threshold-`1/2`
opponent, dominance constant `w`, not attained as `1`, GLOBAL `(1−δ)/2`-optimality) whose expected
non-tie count grows like `k / log k`: there are `c > 0` and `K` with
`c · k / log(k + 2) ≤ E[#non-ties in the first k rounds]` for all `k ≥ K`. At `δ = 0` the count is
`k` exactly (every round is a non-tie). No optimality of the rate is claimed. -/
def EPlusStatement : Prop :=
  ∀ (δ w : ℝ), 0 ≤ δ → δ < 1 → 0 < w → w < 1 →
    ∃ (π : Policy (Fin 2) (Fin 2)) (μ ν : FiniteOpponentSemimeasure 2 2),
      IsMeasureKernel μ ∧ IsMeasureKernel ν ∧
      (∀ (h : History (Fin 2) (Fin 2)) (b : Fin 2), 0 < μ.moveMass h b) ∧
      (∀ (h : History (Fin 2) (Fin 2)) (a : Fin 2), 0 < π h a) ∧
      GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf π ν ∧
      DominatesKernelGame matchingPenniesGame
        (GrainOfTruth.Games.ApproxBoundary.pointPriorOf μ) ν (ENNReal.ofReal w) ∧
      (∃ h : History (Fin 2) (Fin 2), matchingPenniesGame.historyMass ν h = 1 ∧
        matchingPenniesGame.evidence (GrainOfTruth.Games.ApproxBoundary.pointPriorOf μ) h < 1) ∧
      (∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
        0 < matchingPenniesGame.evidence (GrainOfTruth.Games.ApproxBoundary.pointPriorOf μ) h →
        matchingPenniesGame.normalizedValue (GrainOfTruth.Games.ApproxBoundary.pointPriorOf μ)
            ρ δ h ≤
          matchingPenniesGame.normalizedValue (GrainOfTruth.Games.ApproxBoundary.pointPriorOf μ)
            π δ h + (1 - δ) / 2) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        c * k / Real.log (k + 2) ≤ ntCount ν π k) ∧
      (δ = 0 → ∀ k : ℕ, ntCount ν π k = k)

theorem target : EPlusStatement := sorry
