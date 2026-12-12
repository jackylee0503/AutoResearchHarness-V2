# Paper 3 Pillar 3 Spec (`got-batch11` / `APPROXBOUNDARY`): $\eta$-Accurate Predictions Require $\eta = o(1 - \delta)$ — Simulation Upper Bound and Rate-Sharp Recurrent Patient-Agent Lower Bound

Date: 2026-12-12 (Final v3 — incorporates Opus High R1–R4 including the $\theta$-family).
Target candidate: `got-batch11` (`APPROXBOUNDARY`).
Dependencies: `FiniteGames.lean`, `H4MeasurePrior.lean`, `MatchingPenniesDiscountCountability.lean`, `OracleMismatchImpossibility.lean`.

---

## 1. Honest Framing & Mathematical Goal

This theorem establishes the **rate-sharp patience–precision boundary** for $\eta$-accurate predictive priors in repeated finite games, with **zero computability assumptions** (strictly independent of Paper 2; oracle-level incomputability is LTF 2016 Corollary 7, cited in our Steelman section):

- **Part 1 (Steelman Simulation Upper Bound — General $m \times n$ Games):**
  In **every** finite game `G : RewardableZeroCounterGame m n`, if a measure prior `P` is uniformly $\eta$-accurate for a measure kernel `ν` on all `ν`-consistent histories (a uniform off-policy hypothesis *stronger* than the on-policy asymptotic merging of Blackwell–Dubins / LTF 2016), then every $\varepsilon$-Bayes-optimal policy `π` under `(P, δ)` is an **`(ε + 2 * η / (1 - δ))`-best response** against `ν` at every `ν`-consistent history (folklore Kearns–Singh / Kakade simulation lemma).
- **Part 2 (Rate-Sharp $\theta$-Family Recurrent Patient-Agent Lower Bound):**
  Even under Part 1's strong uniform off-policy accuracy hypothesis (full-support measure priors, uniform $\theta(1-\delta)$-accuracy at *every* consistent history, in 2×2 Matching Pennies `payoff a b = if a = b then 1 else 0`), for **every** $\theta \in (0, 1)$, **every** $\eta \in (0, \theta / 6)$, and $\delta := 1 - \eta$, there exist full-support measure kernels `μ, ν` with `EtaAccurateOn matchingPenniesGame (pointPriorOf μ) ν (θ * (1 - δ))` such that **every** exact Bayes-optimal policy `π` for `(pointPriorOf μ, δ)` suffers **true regret $> \theta / 40$ at arbitrarily late on-path histories** (`∀ T : ℕ, ∃ h, T ≤ h.length ∧ 0 < π.historyMass h ∧ 0 < G.historyMass ν h ∧ Regret(π, ν, δ, h) > θ / 40`).
  - **Rate sharpness:** At accuracy $\eta_{\mathrm{TV}} = \theta(1 - \delta)$, Part 1 gives an upper bound of $2\theta$ and Part 2 gives a lower bound of $\theta/40$, bracketing worst-case regret in $(\theta/40, 2\theta]$ for **every** $\theta \in (0, 1)$. Thus $\eta = o(1 - \delta)$ is **necessary and sufficient** for regret to vanish uniformly across patient-agent instances.
  - **Honest misspecification caveat:** Because `P = pointPriorOf μ` is a dogmatic point prior and `μ ⊥ ν` on infinite paths (Trap recurs infinitely often with different exit rates), Part 2 shows Part 1 is rate-sharp under uniform $\eta$-accuracy *without* Bayesian merging — it does not contradict Blackwell–Dubins or Kalai–Lehrer.
- **Part 3 (Worst-Case Non-Commuting Limits):**
  Letting $R(\eta, \delta)$ denote the supremum of persistent on-path regret over all $\eta$-accurate full-support instances at discount $\delta$: for every fixed $\delta < 1$, Part 1 gives $\lim_{\eta \to 0^+} R(\eta, \delta) = 0$; whereas for every fixed $\eta > 0$ and $\theta \in (0, 1)$, for all $\delta \in (\max(1 - \theta/6, 1 - \eta/\theta), 1)$, setting $\eta' := 1 - \delta$ gives $\theta \eta' < \eta$ and persistent on-path regret $> \theta / 40$, so $\liminf_{\delta \to 1^-} R(\eta, \delta) \ge 1/40$.

---

## 2. Formal Definitions & Theorem Statement

```lean
noncomputable def pointPriorOf {m n : ℕ} (ν : FiniteOpponentSemimeasure m n) :
    FiniteSemimeasurePrior m n Unit where
  kernel _ := ν
  weight _ := 1
  total_le_one := by simp

def EtaAccurateOn {m n : ℕ} {Index : Type} (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (ν : FiniteOpponentSemimeasure m n) (η : ℝ) : Prop :=
  ∀ h : History (Fin m) (Fin n), 0 < G.historyMass ν h →
    0 < G.evidence P h ∧
    (∑ b : Fin n, |G.predictReal P h b - (ν.moveMass h b).toReal|) ≤ 2 * η

def EpsOptimalGame {m n : ℕ} {Index : Type} (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (δ ε : ℝ) (π : Policy (Fin m) (Fin n)) : Prop :=
  ∀ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
    0 < G.evidence P h →
      G.normalizedValue P ρ δ h ≤ G.normalizedValue P π δ h + ε
```

**`ApproxBoundaryStatement : Prop`:**
1. **(Part 1 — General $m \times n$ Simulation Lemma & Best-Response Bound):**
   For all `m n : ℕ`, `G : RewardableZeroCounterGame m n`, `Index : Type`, `P`, `ν`, `η δ : ℝ` with `∀ i, IsMeasureKernel (P.kernel i)`, `IsMeasureKernel ν`, `0 ≤ η`, `0 ≤ δ`, `δ < 1`, and `EtaAccurateOn G P ν η`:
   - **(1a)** For every `ρ` and `h` with `0 < G.historyMass ν h`:
     `|G.normalizedValue P ρ δ h - G.normalizedValue (pointPriorOf ν) ρ δ h| ≤ η / (1 - δ)`.
   - **(1b)** For every `ε ≥ 0`, `π` with `EpsOptimalGame G P δ ε π`, `ρ`, and `h` with `0 < G.historyMass ν h`:
     `G.normalizedValue (pointPriorOf ν) ρ δ h ≤ G.normalizedValue (pointPriorOf ν) π δ h + ε + 2 * η / (1 - δ)`.
2. **(Part 2 — Rate-Sharp $\theta$-Family Recurrent Patient-Agent Lower Bound):**
   For every `θ η : ℝ` with `0 < θ`, `θ < 1`, `0 < η`, `η < θ / 6`, letting `δ := 1 - η`:
   There exist full-support measure kernels `μ, ν : FiniteOpponentSemimeasure 2 2` such that:
   - `IsMeasureKernel μ ∧ IsMeasureKernel ν`,
   - `∀ h, 0 < matchingPenniesGame.historyMass ν h → 0 < matchingPenniesGame.historyMass μ h`,
   - `EtaAccurateOn matchingPenniesGame (pointPriorOf μ) ν (θ * (1 - δ))`,
   - `∃ π₀, EpsOptimalGame matchingPenniesGame (pointPriorOf μ) δ 0 π₀` (internal non-vacuity!),
   - For **every** `π` with `EpsOptimalGame matchingPenniesGame (pointPriorOf μ) δ 0 π` and **every** `T : ℕ`, there exist `h` and `ρ` with `T ≤ h.length`, `0 < π.historyMass h`, `0 < matchingPenniesGame.historyMass ν h`, and:
     `matchingPenniesGame.normalizedValue (pointPriorOf ν) π δ h + θ / 40 < matchingPenniesGame.normalizedValue (pointPriorOf ν) ρ δ h`.
3. **(Part 3 — Worst-Case Non-Commuting Limits Corollary):**
   For every `η > 0`, `θ ∈ (0, 1)`, and `δ` with `max (1 - θ / 6) (1 - η / θ) < δ` and `δ < 1`, there exist full-support measure kernels `μ, ν` with `EtaAccurateOn matchingPenniesGame (pointPriorOf μ) ν η` and persistent on-path regret `> θ / 40` at arbitrarily large lengths `T` for every exact Bayes-optimal `π` under `(pointPriorOf μ, δ)`.

---

## 3. Clean Proof Outline

### Part 1 (Simulation Lemma)
Same `q_ν`-weighted finite-horizon induction on `d k h := (1 - δ) * |G.finiteValue P ρ δ k h - G.finiteValue (pointPriorOf ν) ρ δ k h|` using `predictReal_sum_eq_one` (for `Fin n`), `predictReal_pointPriorOf`, and `tv_expectation_bound`.

### Part 2 ($\theta$-Family Renewal Safe/Trap/Cooldown Chain)
Fix `θ ∈ (0, 1)`, `0 < η < θ / 6`, `δ := 1 - η > 5/6`, `k := 1 - θ ∈ (0, 1)`, `s := 3/4 + θ/16 ∈ (3/4, 13/16)`.
Choose `L : ℕ` with `0 < L` and `δ ^ L ≤ θ / 8`.
Automaton `phase L h ∈ {Fork, Safe, Trap, Cooldown r (r < L)}`:
- `Fork`: both `μ, ν` play `(1/2, 1/2)`. Action `a = 1` goes to `Safe`; `a = 0` goes to `Trap`.
- `Safe`: both `μ, ν` play `(s, 1 - s)`. Absorbing.
- `Trap`: `μ` plays `(1 - k*η, k*η)`; `ν` plays `(1 - η, η)`. Move `b = 0` stays in `Trap`; `b = 1` goes to `Cooldown 0`.
- `Cooldown r`: both `μ, ν` play `(1/2, 1/2)`. Transitions `r ↦ r + 1` (if `r + 1 < L`) else `Fork`.

**Phase-uniform verification:**
1. Under `μ`, `π₀ := fun _ => PMF.pure 0` earns stage payoff `≥ 1/2` in every phase (`Fork` `1/2`, `Cooldown` `1/2`, `Trap` `1 - kη ≥ 5/6`, `Safe` `s > 3/4`), so `V_μ(π₀, h) ≥ 1/2` at every history `h` (in particular `V_μ(π₀, Cooldown 0) ≥ 1/2`).
2. Hence `V_μ(π₀, Trap) ≥ (2 + k - 3kη) / (2(1 + k - kη))`, and `V_μ(π₀, Trap) - 3/4 ≥ (θ - 3kη) / (4(1 + k - kη)) > (θ - 3η) / 8 > θ / 16`, so `V_μ(π₀, Trap) > s = V_μ(Safe)`.
3. By phase-wise Bellman supersolution verification, `π₀` is `EpsOptimalGame (pointPriorOf μ) δ 0`, and every exact optimal `π` must play `PMF.pure 0` at every `Fork` and `Trap` history.
4. Under `ν`, phase-uniform finite-horizon induction gives `V_ν(π, Cooldown 0) ≤ 1/2 + δ^L / 2 ≤ 1/2 + θ / 16`, hence `V_ν(π, Trap) ≤ (1 - η)(3/2 + θ/16) / (2 - η) < 3/4 + θ/32`.
5. Deviating to `forceSafe` at any `Fork` history `h` yields regret `≥ δ * (s - (3/4 + θ/32)) = δ * (θ / 32) > (5/6) * (θ / 32) > θ / 40`.
6. Repeating the `Fork → Trap → Cooldown 0 → ... → Fork` cycle `T` times yields an on-path `Fork` history of length `≥ T`.

---

## 4. NonVacuity Requirements (Zero `sorry`)
1. Part 1 witness: `matchingPenniesGame`, `ν := bernoulliKernel (1/2)`, `P := pointPriorOf (bernoulliKernel (1/2 + 1/10))` (`P ≠ pointPriorOf ν`), `η = 1/10`, `δ = 1/2`.
2. Part 2 witness: `θ = 1/2`, `η = 1/20` (`< 1/12`), `δ = 19/20`, verifying `alwaysZero` is `EpsOptimalGame (pointPriorOf μ) δ 0`.
