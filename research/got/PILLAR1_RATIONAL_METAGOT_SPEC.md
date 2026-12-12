# Paper 3 Pillar 1-Plus Spec (`got-batch12` / `RATIONALMETAGOT`): On-Path Mutual-GoT Impossibility for Pure Bayes-Optimal Opponents

Date: 2026-12-12 (Final v3 — incorporates Opus High R1–R6 and S1–S5).
Target candidate: `got-batch12` (`RATIONALMETAGOT`).
Builds on: `OracleMismatchImpossibility.lean` (`got-batch10`, CLOSED).
Dependencies: `FiniteGames.lean`, `H4MeasurePrior.lean`, `MatchingPenniesDiscountCountability.lean`, `OracleMismatchImpossibility.lean`.

---

## 1. Honest Framing & Scope

This theorem establishes a **quantitative, asymmetric, on-policy, Lean-verified necessity result for randomized tie-breaking** in repeated 2×2 Matching Pennies (`matchingPenniesGame.payoff a b = if a = b then 1 else 0`):

- **Mechanism & Literature Positioning:**
  - The root cause is **purity (deterministic play)** of Player 2 combined with mutual Grain of Truth and rationality — it holds **even when both players share the same oracle ($O_1 = O_2$)**.
  - Qualitatively, this is a finite-horizon, $\varepsilon$-tolerant, asymmetric (Player 1 may mix arbitrarily), on-path-only refinement of Kalai–Lehrer (1993), Nachbar (1997, 2005), Foster–Young (2001), and the Fallenstein–Taylor–Christiano (2015) observation that reflective-oracle agents must randomize in Matching Pennies.
  - **Honest scope vs. LTF (2016) / Wyeth et al. (2025):** LTF (2016) obtains $\varepsilon$-Nash convergence using **Thompson sampling** and **randomized tie-breaking** via a shared reflective oracle. This theorem does *not* contradict LTF (2016); rather, it proves that **randomized tie-breaking is strictly necessary** for mutual Grain of Truth among Bayes-optimal agents — standard deterministic-tie-breaking AIXI$^{O}$ cannot achieve mutual GoT even under a shared oracle.
  - **Differentiation from Paper 2 (`H5` / `DetEst` / WHLT25 §8):** In Paper 2, a single agent's prior class must be self-dominating and best-response closed, directly containing an adversarial exploiter. Here, there are **two independent priors** $(P_1, P_2)$ with no hardcoded exploiter: exploitation emerges endogenously from Player 2's own Bayes-optimality + Grain of Truth about $\pi_1$.
  - **Discount-factor & tolerance scope:** Our proof uses a common discount factor $\delta_1 = \delta_2 = \delta \in [0, 1)$ (the heterogeneous $\delta_1 \ne \delta_2$ case is open) and tolerance $\varepsilon_1 + \varepsilon_2 < (1 - \delta) / 2$ (equivalently, less than half of one stage payoff in unnormalized units, $\delta$-free in those units). Sharpness witness S3 shows the true threshold $\tau(\delta)$ lies in $[(1-\delta)/2, 1/2]$ (tight at $\delta = 0$).
  - **Oracle-system scope:** Part 2 reuses the existing `ReflectiveOracleSystem` from `OracleMismatchImpossibility.lean` unchanged (preserving `got-batch10` replay) and uses only `completion_isMeasure` and `universalPrior_weight_pos`.

---

## 2. Formal Definitions & Theorem Statement

### Single Game via Action-Flip Symmetry
Model Player 2 directly in `matchingPenniesGame` by flipping Player 2's own action bit (`flip : Fin 2 → Fin 2 := fun x => 1 - x`):
- `toP2 : History (Fin 2) (Fin 2) → History (Fin 2) (Fin 2)` maps each step `(a, Percept.mk b r)` to `(flip b, Percept.mk a (1 - r))`.
- `fromP2 : History (Fin 2) (Fin 2) → History (Fin 2) (Fin 2)` maps each step `(b', Percept.mk a r')` to `(a, Percept.mk (flip b') (1 - r'))`.
- Exact inverses: `fromP2 (toP2 h) = h` and `toP2 (fromP2 g) = g`, commuting with prefixes.
- Payoff consistency (over `ℚ`): `r = matchingPenniesGame.payoff a b ↔ 1 - r = matchingPenniesGame.payoff (flip b) a`.
- `p1AsOpponent (π₁ : Policy (Fin 2) (Fin 2)) : FiniteOpponentSemimeasure 2 2` has `moveMass g a := π₁ (fromP2 g) a` (`IsMeasureKernel`).
- `p2AsOpponent (π₂ : Policy (Fin 2) (Fin 2)) : FiniteOpponentSemimeasure 2 2` has `moveMass h b := π₂ (toP2 h) (flip b)` (`IsMeasureKernel`); for pure `π₂`, `p2AsOpponent (fun g => PMF.pure (π₂ g)) = ofPureOpponent (fun h => flip (π₂ (toP2 h)))`.

### Stochastic-Kernel Dominance & On-Path Optimality
```lean
def DominatesKernel {Index : Type} (P : FiniteSemimeasurePrior 2 2 Index)
    (ν : FiniteOpponentSemimeasure 2 2) (w : ℝ≥0∞) : Prop :=
  0 < w ∧ ∀ h : History (Fin 2) (Fin 2),
    w * matchingPenniesGame.historyMass ν h ≤ matchingPenniesGame.evidence P h

def EpsOptimalOnPath {Index : Type} (P : FiniteSemimeasurePrior 2 2 Index)
    (δ ε : ℝ) (π : Policy (Fin 2) (Fin 2)) : Prop :=
  ∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
    0 < π.historyMass h → 0 < matchingPenniesGame.evidence P h →
      matchingPenniesGame.normalizedValue P ρ δ h ≤
        matchingPenniesGame.normalizedValue P π δ h + ε
```

**`RationalMetaGoTStatement : Prop`:**
1. **(Part 1 — On-Path Mutual-GoT Impossibility for Rational Pure Player 2):**
   For every `Index₁ Index₂ : Type`, measure priors `P₁ : FiniteSemimeasurePrior 2 2 Index₁`, `P₂ : FiniteSemimeasurePrior 2 2 Index₂` (`∀ i, IsMeasureKernel`), `δ ∈ [0, 1)`, `ε₁, ε₂ ≥ 0` with `ε₁ + ε₂ < (1 - δ) / 2`, `π₁ : Policy (Fin 2) (Fin 2)` with `EpsOptimalOnPath P₁ δ ε₁ π₁`, pure `π₂ : History (Fin 2) (Fin 2) → Fin 2` with `EpsOptimalOnPath P₂ δ ε₂ (fun g => PMF.pure (π₂ g))`, and `w₁ w₂ : ℝ≥0∞`:
   `¬ (DominatesKernel P₁ (ofPureOpponent (fun h => flip (π₂ (toP2 h)))) w₁ ∧ DominatesKernel P₂ (p1AsOpponent π₁) w₂)`.
2. **(Part 2 — Universal Exclusion in `ReflectiveOracleSystem`, Including Shared $O_1 = O_2$):**
   For every `S : ReflectiveOracleSystem`, every reflective `O₁, O₂`, every `δ ∈ [0, 1)`, `ε₁, ε₂ ≥ 0` with `ε₁ + ε₂ < (1 - δ) / 2`, every `π₁` with `EpsOptimalOnPath (S.universalPrior O₁ hO₁) δ ε₁ π₁`, if `∃ T₁, S.completion O₂ T₁ = p1AsOpponent π₁`, then for **every** pure `π₂` with `EpsOptimalOnPath (S.universalPrior O₂ hO₂) δ ε₂ (fun g => PMF.pure (π₂ g))`:
   `∀ T : S.Prog, S.completion O₁ T ≠ ofPureOpponent (fun h => flip (π₂ (toP2 h)))`.

---

## 3. Clean Proof Outline (~550–650 lines, Single-Run Feasible)

### Named Key Lemmas
1. `DominatesKernel.le_one`: evaluating at `h = []` gives `w ≤ evidence P [] ≤ 1`, hence `0 < w.toReal ≤ 1`.
2. `historyMass_p1AsOpponent_consistent`: on any reward-consistent history `h` (in particular any `opp₂`-consistent history), `matchingPenniesGame.historyMass (p1AsOpponent π₁) (toP2 h) = π₁.historyMass h`.
3. `value_transfer`: for a measure prior `P` and a true measure kernel `ν`, `|V^P(π, h) - V^{pointPrior ν}(π, h)| ≤ ∑_{s < L} E^{ν, π}_s[TV(pred_P, ν)] + δ^L`.
4. `zero_sum_transport`: at any `π₁`-reachable, `opp₂`-consistent history `h`, `V^{pointPrior (ofPureOpponent opp₂)}(π₁, h) + V^{pointPrior (p1AsOpponent π₁)}(pure ∘ π₂, toP2 h) = 1`.
5. `bhattacharyya_tv`: from `log y ≤ y - 1` at `y = √(q / p)`, `KL(p ‖ q) ≥ ∑ (√p - √q)^2 ≥ TV(p, q)^2` for binary distributions.

### Part 1 (On-Policy Joint-Trajectory Merging)
Let `opp₂ h := flip (π₂ (toP2 h))`. Assume both `DominatesKernel P₁ (ofPureOpponent opp₂) w₁` and `DominatesKernel P₂ (p1AsOpponent π₁) w₂`.
1. Joint expectation `E^Q_t` along `π₁ × opp₂` (reusing `OracleMismatchImpossibility` tree-expectation machinery): every supported `h` is `π₁`-reachable and `opp₂`-consistent, with `w₁ ≤ evidence P₁ h` and `w₂ * π₁.historyMass h ≤ evidence P₂ (toP2 h)`.
2. Telescoping: `∑_{t < CL} E^Q_t[e₁] ≤ log(1 / w₁.toReal)` and `∑_{t < CL} E^Q_t[TV(π₁, q₂)^2] ≤ ∑_{t < CL} E^Q_t[KL(π₁ ‖ q₂)] ≤ log(1 / w₂.toReal)`.
3. Constants: `Δ := (1 - δ) / 2 - (ε₁ + ε₂) > 0`; pick `L ≥ 1` with `2 * δ^L < Δ / 3`; pick `η > 0` with `2 * η + Real.sqrt (L * η) < Δ / 3`; set `C := Nat.floor ((Real.log (1 / w₁.toReal) + Real.log (1 / w₂.toReal)) / η) + 1`.
4. Pigeonhole yields on-path `h_T` with `∑_{s < L} E^Q_s[e₁] ≤ η` and `∑_{s < L} E^Q_s[TV(π₁, q₂)^2] ≤ η`.
5. `forceAt h_T (opp₂ h_T) unifPolicy` + `value_transfer` gives `V_{true, 1} ≥ 1/2 + (1 - δ)/2 - ε₁ - δ^L - 2η`; `unifPolicy` + `value_transfer` + Cauchy–Schwarz gives `V_{true, 2} ≥ 1/2 - ε₂ - δ^L - √(Lη)`.
6. `zero_sum_transport` gives `1 = V_{true, 1} + V_{true, 2} ≥ 1 + Δ - 2δ^L - (2η + √(Lη)) > 1 + Δ / 3 > 1` — contradiction!

### Part 2
Immediate from Part 1 + mixture-dominance lemma (`P.weight T * historyMass (P.kernel T) h ≤ evidence P h`).

---

## 4. NonVacuity Requirements (Zero `sorry`)
`NonVacuity.lean` proves:
1. **Hypothesis-necessity witnesses for Part 1:**
   - Dropping P2-GoT: `π₁ ≡ 1`, `P₁ = point(opp ≡ 1)`, `P₂ = point(P1 ≡ 0)`, `π₂ ≡ 0` (flipped coords, true move `b ≡ 1`) — both exact optimal, P1 has GoT.
   - Dropping P1-GoT: `π₁ ≡ 0`, `P₁ = point(opp ≡ 0)`, `P₂ = point(P1 ≡ 0)`, `π₂ ≡ 0` — both exact optimal, P2 has GoT.
   - Dropping purity of `π₂` (via `p2AsOpponent` bridge): `P₁ = P₂ = bernoulliPrior (1/2)`, `π₁ = π₂ = unifPolicy` — mutual GoT + exact optimality.
2. **Sharpness threshold-sandwich witness (S3):** `π₁ = unif`, `P₁ = point(const 1)`, `P₂ = point(unif)`, `π₂ ≡ 0` gives mutual GoT with `ε₁ = 1/2`, `ε₂ = 0` for all `δ ∈ [0, 1)`.
3. **Non-degenerate shared-oracle (`O₁ = O₂`) witness for Part 2 (S4):** toy `ReflectiveOracleSystem` with `O = {T = 0 ↦ unif, T ≥ 1 ↦ const 1}`, `π₁ ≡ 1` exact optimal, `p1AsOpponent π₁ = const 1 ∈ range (completion O)`.
