# Paper 3 M2 Spec (`got-batch13` / `ZEROSUMGEN`): Quantitative Game-Invariant ($\Delta_G$) GoT Collapse & Pure-Opponent Mutual-GoT Impossibility for `RewardableZeroCounterGame m n`

Date: 2026-12-12 (Final v2 — incorporates all Opus High red-team fixes 1–7).
Target candidate: `got-batch13` (`ZEROSUMGEN`).
Generalizes: `OracleMismatchImpossibility.lean` (`got-batch10`, CLOSED) and `RationalMetaGoT.lean` (`got-batch12`, CLOSED & promoted) from 2×2 Matching Pennies to general finite `RewardableZeroCounterGame m n` (covering $k \times k$ Matching Pennies, 3×3 Rock–Paper–Scissors, etc.).
Dependencies: `FiniteGames.lean`, `H4MeasurePrior.lean`, `ApproxBoundary.lean`, `OracleMismatchImpossibility.lean`, `RationalMetaGoT.lean`.

---

## 1. Honest Framing & Scope

This theorem provides a **quantitative, game-invariant ($\Delta_G$), Lean-verified formalization** of Nachbar (1997, 2005) / Foster–Young (2001) / Kalai–Lehrer (1993) impossibility within our finite-game assumption system (complementing Paper 2's `T3FiniteStatement` $m \times n$ / RPS computability barrier with measure-prior dominance and two-player mutual-GoT impossibility):

- **Exact game classes:**
  - **Part 1:** Every `G : RewardableZeroCounterGame m n` (`[NeZero m] [NeZero n]`) admitting a pure-column best-response floor `pureFloor` strictly above `G.stageCap` (`Δ := pureFloor - G.stageCap > 0`; Player 2 has no pure security strategy capping Player 1 below `pureFloor`).
  - **Part 2:** Additionally, a paired zero-sum transpose `G₂ : RewardableZeroCounterGame n m` satisfying `∀ a b, G₂.payoff b a = 1 - G.payoff a b` (which holds for symmetric zero-sum games such as $k \times k$ Matching Pennies and 3×3 Rock–Paper–Scissors; arbitrary non-rewardable bare payoff matrices are deferred to future work).
- **Honest scope vs. Reflective Oracles:** Part 1 uses a pure stage exploiter (`Classical.choose (G.stageCap_bound ...)`) and Part 2 assumes a pure on-path `ε₂`-optimal `π₂` (confirming the necessity of randomized tie-breaking, as in LTF 2016 / Wyeth et al. 2025).

---

## 2. Formal Definitions & Theorem Statement

```lean
noncomputable def stageExploiter {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (π₁ : Policy (Fin m) (Fin n)) (h : History (Fin m) (Fin n)) : Fin n :=
  Classical.choose (G.stageCap_bound (π₁ h))

noncomputable def bestRow {m n : ℕ} (G : RewardableZeroCounterGame m n)
    {pureFloor : ℝ} (hpf : ∀ b : Fin n, ∃ a : Fin m, pureFloor ≤ (G.payoff a b : ℝ))
    (b : Fin n) : Fin m :=
  Classical.choose (hpf b)

def toP2Gen {m n : ℕ} (h : History (Fin m) (Fin n)) : History (Fin n) (Fin m) :=
  h.map fun x => (x.2.observation, ⟨x.1, 1 - x.2.reward⟩)

def fromP2Gen {m n : ℕ} (g : History (Fin n) (Fin m)) : History (Fin m) (Fin n) :=
  g.map fun x => (x.2.observation, ⟨x.1, 1 - x.2.reward⟩)

noncomputable def p1AsOppGen {m n : ℕ} (π₁ : Policy (Fin m) (Fin n)) :
    FiniteOpponentSemimeasure n m where
  moveMass g a := π₁ (fromP2Gen g) a
  mass_le_one g := by
    have h1 : (∑ a : Fin m, π₁ (fromP2Gen g) a) = 1 := by
      simpa [tsum_fintype] using (π₁ (fromP2Gen g)).tsum_coe
    exact h1.le

def DominatesPureGame {m n : ℕ} {Index : Type} (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (opp : History (Fin m) (Fin n) → Fin n)
    (w : ℝ≥0∞) : Prop :=
  0 < w ∧ ∀ h : History (Fin m) (Fin n),
    G.historyMass (ofPureOpponent opp) h = 1 → w ≤ G.evidence P h

def DominatesKernelGame {m n : ℕ} {Index : Type} (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (ν : FiniteOpponentSemimeasure m n)
    (w : ℝ≥0∞) : Prop :=
  0 < w ∧ ∀ h : History (Fin m) (Fin n),
    w * G.historyMass ν h ≤ G.evidence P h

def EpsOptimalOnPathGame {m n : ℕ} {Index : Type} (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (δ ε : ℝ) (π : Policy (Fin m) (Fin n)) : Prop :=
  ∀ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
    0 < π.historyMass h → 0 < G.evidence P h →
      G.normalizedValue P ρ δ h ≤ G.normalizedValue P π δ h + ε
```

**`ZeroSumGenStatement : Prop`:**
1. **(Part 1a — Persistent `γ < Δ` Nash Failure):**
   For all `m n : ℕ` (`[NeZero m] [NeZero n]`), `G : RewardableZeroCounterGame m n`, `pureFloor : ℝ`, `hpf : ∀ b : Fin n, ∃ a : Fin m, pureFloor ≤ (G.payoff a b : ℝ)`, `π₁`, `h`, `δ ∈ [0, 1)` with `G.historyMass (ofPureOpponent (stageExploiter G π₁)) h = 1`:
   `G.normalizedValue (pointPriorOf (ofPureOpponent (stageExploiter G π₁))) π₁ δ h ≤ G.stageCap ∧ pureFloor ≤ G.normalizedValue (pointPriorOf (ofPureOpponent (stageExploiter G π₁))) (fun u => PMF.pure (bestRow G hpf (stageExploiter G π₁ u))) δ h`.
2. **(Part 1b — Quantitative $\delta$-Free GoT Collapse, `ε < Δ`, Explicit Round Bound):**
   For all `m n : ℕ` (`[NeZero m] [NeZero n]`), `G : RewardableZeroCounterGame m n`, `pureFloor : ℝ`, `hpf`, `0 < pureFloor - G.stageCap`, `Index : Type`, `P₁ : FiniteSemimeasurePrior m n Index` (`∀ i, IsMeasureKernel (P₁.kernel i)`), `π₁`, `δ ∈ [0, 1)`, `ε ∈ [0, pureFloor - G.stageCap)`, `w : ℝ≥0∞` with `DominatesPureGame G P₁ (stageExploiter G π₁) w`, and `L ≥ 1` with `δ ^ L ≤ ((pureFloor - G.stageCap) - ε) / 4`:
   There exist `h` and `ρ` with
   `h.length < (Nat.floor (Real.log (1 / w.toReal) / (((pureFloor - G.stageCap) - ε) / (8 * (m : ℝ) ^ L))) + 1) * L`,
   `0 < G.evidence P₁ h`, and `G.normalizedValue P₁ π₁ δ h + ε < G.normalizedValue P₁ ρ δ h`.
3. **(Part 1c — On-Policy $\pi_1$-Reachable GoT Collapse, `ε < (1 - δ) * Δ`):**
   For all `m n : ℕ` (`[NeZero m] [NeZero n]`), `G`, `pureFloor`, `hpf`, `0 < pureFloor - G.stageCap`, `p_sec : PMF (Fin m)` with `∀ b : Fin n, G.stageCap ≤ ∑ a : Fin m, (p_sec a).toReal * (G.payoff a b : ℝ)`, `Index : Type`, `P₁` (`∀ i, IsMeasureKernel (P₁.kernel i)`), `π₁`, `δ ∈ [0, 1)`, `ε ∈ [0, (1 - δ) * (pureFloor - G.stageCap))`, `w` with `DominatesPureGame G P₁ (stageExploiter G π₁) w`:
   There exist `h` and `ρ` with `0 < π₁.historyMass h`, `0 < G.evidence P₁ h`, and `G.normalizedValue P₁ π₁ δ h + ε < G.normalizedValue P₁ ρ δ h`.
4. **(Part 2 — General $m \times n$ Rational-vs-Rational Pure-Opponent Mutual-GoT Impossibility):**
   For all `m n : ℕ` (`[NeZero m] [NeZero n]`), `G : RewardableZeroCounterGame m n`, `G₂ : RewardableZeroCounterGame n m` with `∀ a b, G₂.payoff b a = 1 - G.payoff a b`, `vStar pureFloor : ℝ` with `∃ p_sec : PMF (Fin m), ∀ b : Fin n, vStar ≤ ∑ a : Fin m, (p_sec a).toReal * (G.payoff a b : ℝ)`, `∃ q_sec : PMF (Fin n), ∀ a : Fin m, 1 - vStar ≤ ∑ b : Fin n, (q_sec b).toReal * (G₂.payoff b a : ℝ)`, `hpf : ∀ b : Fin n, ∃ a : Fin m, pureFloor ≤ (G.payoff a b : ℝ)`, `0 < pureFloor - vStar`, `Index₁ Index₂ : Type`, measure priors `P₁, P₂` (`∀ i, IsMeasureKernel`), `δ ∈ [0, 1)`, `ε₁, ε₂ ≥ 0` with `ε₁ + ε₂ < (1 - δ) * (pureFloor - vStar)`, `π₁` with `EpsOptimalOnPathGame G P₁ δ ε₁ π₁`, pure `π₂ : History (Fin n) (Fin m) → Fin n` with `EpsOptimalOnPathGame G₂ P₂ δ ε₂ (fun g => PMF.pure (π₂ g))`, `w₁ w₂ : ℝ≥0∞`:
   `¬ (DominatesKernelGame G P₁ (ofPureOpponent (fun h => π₂ (toP2Gen h))) w₁ ∧ DominatesKernelGame G₂ P₂ (p1AsOppGen π₁) w₂)`.

---

## 3. Proof Notes & Lean Traps
- **Bound `Δ ≤ 1`:** Using `[NeZero m]`, `G.stageCap_bound (PMF.pure ⟨0, NeZero.pos m⟩)` and `0 ≤ payoff ≤ 1` give `0 ≤ G.stageCap` and `pureFloor ≤ 1`, hence `Δ ≤ 1`, so `1 + Δ ≤ 2`.
- **1c constants:** Choose `L ≥ 1` with `δ ^ L ≤ ((1 - δ) * Δ - ε) / 4` and `η > 0` with `2 * η < ((1 - δ) * Δ - ε) / 4`.
- **`Real.log 0 = 0` trap in Part 2 KL:** Always establish `0 < predictReal P₂ (toP2Gen h) a` on `supp(π₁ h)` from `DominatesKernelGame G₂ P₂ (p1AsOppGen π₁) w₂` before applying `log y ≤ y - 1`.
- **General `m`-action Bhattacharyya:** `KL(p ‖ q) ≥ ∑_a (√p_a - √q_a)^2 ≥ TV(p, q)^2` (via Cauchy–Schwarz, independent of `m`).

---

## 4. NonVacuity Requirements (Zero `sorry`)
`NonVacuity.lean` proves on **3×3 Rock–Paper–Scissors** (`m = n = 3`, `vStar = 1/2`, `pureFloor = 1`, `Δ = 1/2`, `G₂ = G`):
1. All game-level hypotheses of Parts 1 and 2 (`p_sec = q_sec = uniform_3`).
2. Agent-level hypothesis-necessity witnesses for Part 2 (dropping P1-GoT, dropping P2-GoT via point priors on deterministic RPS strategies).
3. Sharpness witness for 1b (`π₁ = uniform_3` against point prior on exploiter achieves regret `≤ 1/2 = Δ`).
