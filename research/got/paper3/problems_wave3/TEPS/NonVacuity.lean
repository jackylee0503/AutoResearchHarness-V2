import Library.GrainOfTruth.Games.MovingTarget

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

/-- `TEPS` (Paper 3 continuation, target T with `ε > 0` and a reward-consistent hit; CONDITIONAL on the
sampler-algebra semantics, which are premises, not conclusions). Fix `π`, a same-`O` sampler algebra `S`
for `π`, `0 ≤ δ < 1`, `ε ≥ 0`, and suppose `π` is globally `ε`-Bayes-optimal under `S.ζ`. For every
a.s.-halting sampler `T` with `ε + κ ≤ λ̄_T(1|h) ≤ 1 − ε − κ` (`κ > 0`), every `L > 0` with `δ^L ≤ κ/4`
and every valid prefix `s`, there are `w > 0` (the dominance constant of the column machine "replay `s`,
then query `O(Z, h, 1/2)` with `Z` = fair mix of `T_π` and the complement of `T`, output the complement")
and a history `h ⊒ s` of depth `< |s| + detcapDepth 2 w 1 (1 − ε − κ) ε L` such that
(i) `h` is reward-consistent for the hard-coded target opponent (it lies on that opponent's play), and
(ii) `π(1|h) = λ̄_T(1|h)` EXACTLY. -/
def TSampEpsStatement : Prop :=
  ∀ (π : Policy (Fin 2) (Fin 2)) (S : SamplerAlgebra π) (δ ε : ℝ),
    0 ≤ δ → δ < 1 → 0 ≤ ε →
    (∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.evidence S.ζ h →
      matchingPenniesGame.normalizedValue S.ζ ρ δ h ≤
        matchingPenniesGame.normalizedValue S.ζ π δ h + ε) →
    ∀ (T : S.Mach) (κ : ℝ) (L : ℕ) (s : History (Fin 2) (Fin 2)),
      S.Halts T → 0 < κ → (∀ h, ε + κ ≤ S.prob T h ∧ S.prob T h ≤ 1 - ε - κ) →
      0 < L → δ ^ L ≤ κ / 4 → Valid s →
      ∃ w : ℝ≥0∞, 0 < w ∧ ∃ h : History (Fin 2) (Fin 2), s <+: h ∧
        h.length < s.length + detcapDepth 2 w 1 (1 - ε - κ) ε L ∧
        matchingPenniesGame.historyMass
          (ofPureOpponent (hardcodeOpp s (targetOpp π (S.prob T)))) h = 1 ∧
        (π h 1).toReal = S.prob T h

namespace TEpsNV
/-- Validity is satisfiable (the empty prefix), and `Valid` is not trivially true: a history whose
recorded reward is inconsistent with the matching-pennies percept is invalid. The inhabitation of
`SamplerAlgebra π` for every `π` (without optimality) is the separate harness problem `TSAMPNV`. -/
theorem nv_sanity_1 : Valid [] := by
  simp [Valid, RewardableZeroCounterGame.historyMass]
end TEpsNV
