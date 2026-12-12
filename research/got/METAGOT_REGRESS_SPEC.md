# Paper 3 Headline Spec (`got-batch14` / `METAGOTREGRESS`): Generalized Knife-Edge Minimax Forcedness & Countable Meta-Prior Escape for Full-Support Randomized Rational Opponents

Date: 2026-12-12 (Final v2 — incorporates adversarial red-team fixes C1–C7 and framing adjustments F1–F4).
Target candidate: `got-batch14` (`METAGOTREGRESS`).
Builds on: `FiniteGames.lean`, `H4MeasurePrior.lean`, `ApproxBoundary.lean`, `ZeroSumGen.lean`.

---

## 1. Honest Framing & Mathematical Scope

This theorem generalizes Paper 3's impossibility results (`got-batch10`, `got-batch12`, `got-batch13`) in three simultaneous dimensions — **arbitrary finite zero-sum games** (`RewardableZeroCounterGame m n`), **arbitrary stochastic policies** (removing the purity restriction via uniform exploitability margin `β > 0`), and **arbitrary countable meta-priors** (`Ξ = ∑_k metaW_k · ξ^{O_k}` over any countable family of reflective oracles) — with **zero computability assumptions** (strictly independent of Paper 2):

- **Part 1 (Knife-Edge Minimax Forcedness for Arbitrary Randomized Policies):**
  In **every** paired zero-sum game `(G, G₂)` with minimax value `vStar`, for **every** pair of measure priors `(P₁, P₂)` (compatible with both shared and mismatched oracles), **every** `δ ∈ [0, 1)`, **every** uniform exploitability margin `β > 0`, **every** `ε₁, ε₂ ≥ 0` with `ε₁ + ε₂ < (1 - δ) * β`, **every** on-path `ε₁`-optimal `π₁`, and **every** (possibly **strictly full-support randomized**) on-path `ε₂`-optimal `π₂` satisfying `NonMinimaxMargin G π₂ vStar β`:
  **Mutual Grain of Truth (`DominatesKernelGame G P₁ (p2AsOppGen π₂) w₁ ∧ DominatesKernelGame G₂ P₂ (p1AsOppGen π₁) w₂`) is IMPOSSIBLE.**
  *(Honest scope: Part 1 holds regardless of oracle identity; it rules out a persistent uniform exploitability margin `β > (ε₁ + ε₂) / (1 - δ)` across all histories. Fully mixed minimax equilibria with `β = 0` are compatible with mutual GoT, as verified by our shared-oracle RPS witness in `NonVacuity.lean`.)*

- **Part 2 ($\delta$-Free Persistent Everywhere $\gamma$-Nash Failure):**
  Under `NonMinimaxMargin G π₂ vStar β`, at **every** reward-consistent history `h` (even zero-probability histories from `[]`), the deterministic best-row deviator guarantees `≥ vStar + β` at every stage against `π₂`, while `q_sec` guarantees `≥ 1 - vStar` at every stage against `π₁`. By stochastic zero-sum transport (`V₁ + V₂ = 1`), the sum of Player 1's and Player 2's true regrets against each other is **`≥ β`** ($\delta$-free!), so at least one player suffers true regret `≥ β / 2` everywhere (`(π₁, π₂)` is never a `γ`-Nash equilibrium for any `γ < β / 2`).

- **Part 3 (One-Step Escape from Any Fixed Countable Meta-Prior `Ξ = ∑_k metaW_k · ξ^{O_k}`):**
  In **every** axiomatic `ReflectiveOracleSystemGen m n` (capturing measure completions, positive universal-prior weights, and Wyeth et al. 2025 App. C single-kernel extension `covers_measure2`), for **every** countable family of reflective oracles `O : ℕ → S.Oracle` and positive meta-weights `metaW` (`∑' k, metaW k ≤ 1`) forming the flattened countable meta-prior `Ξ := metaPrior S O hO metaW hW_sum`, for **every** `π₁` that is on-path `ε₁`-optimal under `Ξ`, and **every** `ε₂ > 0`, `λ ∈ (0, 1)` with `λ ≤ ε₂ * (1 - δ)`, `λ < pureFloor - vStar`, and `ε₁ + ε₂ < (1 - δ) * ((pureFloor - vStar) - λ)`:
  1. There exists a reflective oracle `O*` covering `p1AsOppGen π₁`, **and for EVERY such `O*`**, the full-support `λ`-perturbed Bellman policy `π₂ := randBellmanPolicy G₂ (S.universalPrior2 O* hO*) δ λ hλ0 hλ1` satisfies:
     - **(3a — Strictly Full-Support Randomized):** `∀ g b, λ / (n : ℝ) ≤ (π₂ g b).toReal` (hence `0 < π₂ g b`),
     - **(3b — Globally `ε₂`-Bayes-Optimal under `ξ^{O*}`):** `EpsOptimalGame G₂ (S.universalPrior2 O* hO*) δ ε₂ π₂` (via the exact finite-horizon Bellman contraction `λ / (1 - (1 - λ) * δ) ≤ λ / (1 - δ) ≤ ε₂`),
     - **(3c — Escapes the ENTIRE Fixed Countable Meta-Prior `Ξ`):** `∀ (k : ℕ) (T : S.Prog), S.completion1 (O k) T ≠ p2AsOppGen π₂` and `∀ w₁, ¬ DominatesKernelGame G Ξ (p2AsOppGen π₂) w₁`,
     - **(3d — $\delta$-Free Persistent Regret Everywhere):** At every `RewardConsistent G h`, the sum of true regrets of `π₁` and `π₂` is `≥ (pureFloor - vStar) - λ`.
  *(Honest scope: Part 3 proves that small uniform full-support trembles around deterministic Bayes selectors preserve the obstruction and escape any fixed countable meta-prior in one step; `covers_measure2` is an axiomatic interface abstracting Wyeth App. C.)*

---

## 2. Formal Definitions & Theorem Statement

```lean
/-- View Player 2's arbitrary stochastic policy `π₂` as an opponent semimeasure in Player 1's coordinates. -/
noncomputable def p2AsOppGen {m n : ℕ} (π₂ : Policy (Fin n) (Fin m)) :
    FiniteOpponentSemimeasure m n where
  moveMass h b := π₂ (toP2Gen h) b
  mass_le_one h := by
    have h1 : (∑ b : Fin n, π₂ (toP2Gen h) b) = 1 := by
      simpa [tsum_fintype] using (π₂ (toP2Gen h)).tsum_coe
    exact h1.le

/-- Reward consistency of a history `h` in game `G`: every step's recorded reward equals `G.payoff`. -/
def RewardConsistent {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (h : History (Fin m) (Fin n)) : Prop :=
  ∀ x ∈ h, x.2.reward = G.payoff x.1 x.2.observation

/-- `π₂` has uniform exploitability margin `β` above `vStar` in game `G`: at every history `g`,
some row `a` earns at least `vStar + β` in expectation against `π₂ g`. -/
def NonMinimaxMargin {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (π₂ : Policy (Fin n) (Fin m)) (vStar β : ℝ) : Prop :=
  ∀ g : History (Fin n) (Fin m), ∃ a : Fin m,
    vStar + β ≤ ∑ b : Fin n, (π₂ g b).toReal * (G.payoff a b : ℝ)

/-- Full-support `λ`-perturbed Bellman policy: mixes `(1 - λ)` on the exact `0`-optimal
Dirac-valued `bellmanPolicy G P δ` with `λ` on the uniform distribution over `Fin m`. -/
noncomputable def randBellmanPolicy {m n : ℕ} [NeZero m] [NeZero n]
    (G : RewardableZeroCounterGame m n) {Index : Type*}
    (P : FiniteSemimeasurePrior m n Index) (δ λ : ℝ)
    (hλ0 : 0 < λ) (hλ1 : λ < 1) : Policy (Fin m) (Fin n) :=
  fun h =>
    PMF.ofFintype
      (fun a : Fin m =>
        ENNReal.ofReal ((1 - λ) * (bellmanPolicy G P δ h a).toReal + λ / (m : ℝ)))
      (by ...)

/-- Generalized axiomatic reflective-oracle system over `m × n` zero-sum games. -/
structure ReflectiveOracleSystemGen (m n : ℕ) where
  Prog : Type
  Oracle : Type
  IsReflective : Oracle → Prop
  completion1 : Oracle → Prog → FiniteOpponentSemimeasure m n
  completion2 : Oracle → Prog → FiniteOpponentSemimeasure n m
  completion1_isMeasure : ∀ O T, IsReflective O → IsMeasureKernel (completion1 O T)
  completion2_isMeasure : ∀ O T, IsReflective O → IsMeasureKernel (completion2 O T)
  universalPrior1 : (O : Oracle) → IsReflective O → FiniteSemimeasurePrior m n Prog
  universalPrior2 : (O : Oracle) → IsReflective O → FiniteSemimeasurePrior n m Prog
  universalPrior1_kernel : ∀ O hO T, (universalPrior1 O hO).kernel T = completion1 O T
  universalPrior2_kernel : ∀ O hO T, (universalPrior2 O hO).kernel T = completion2 O T
  universalPrior1_weight_pos : ∀ O hO T, 0 < (universalPrior1 O hO).weight T
  universalPrior2_weight_pos : ∀ O hO T, 0 < (universalPrior2 O hO).weight T
  covers_measure2 :
    ∀ ν : FiniteOpponentSemimeasure n m, IsMeasureKernel ν →
      ∃ (O : Oracle) (_hO : IsReflective O) (T : Prog), completion2 O T = ν

/-- Flattened countable meta-prior `Ξ = ∑_k metaW_k · ξ^{O_k}` on `ℕ × S.Prog`. -/
noncomputable def metaPrior {m n : ℕ} (S : ReflectiveOracleSystemGen m n)
    (O : ℕ → S.Oracle) (hO : ∀ k, S.IsReflective (O k))
    (metaW : ℕ → ℝ≥0∞) (hW_sum : (∑' k, metaW k) ≤ 1) :
    FiniteSemimeasurePrior m n (ℕ × S.Prog) where
  kernel p := S.completion1 (O p.1) p.2
  weight p := metaW p.1 * (S.universalPrior1 (O p.1) (hO p.1)).weight p.2
  total_le_one := by ...
```

### `MetaGoTRegressStatement : Prop`
1. **Part 1 (Knife-Edge Minimax Forcedness — General Randomized Mutual-GoT Impossibility):**
   `∀ m n [NeZero m] [NeZero n] G G₂ vStar β Index₁ Index₂ P₁ P₂ δ ε₁ ε₂ π₁ π₂ w₁ w₂`,
   zero-sum transpose `∀ a b, G₂.payoff b a = 1 - G.payoff a b`, security strategies `p_sec` (`≥ vStar`) and `q_sec` (`≥ 1 - vStar`), `0 < β`, measure priors `P₁, P₂`, `0 ≤ δ < 1`, `0 ≤ ε₁`, `0 ≤ ε₂`, `ε₁ + ε₂ < (1 - δ) * β`, `EpsOptimalOnPathGame G P₁ δ ε₁ π₁`, `EpsOptimalOnPathGame G₂ P₂ δ ε₂ π₂`, `NonMinimaxMargin G π₂ vStar β` →
   `¬ (DominatesKernelGame G P₁ (p2AsOppGen π₂) w₁ ∧ DominatesKernelGame G₂ P₂ (p1AsOppGen π₁) w₂)`.
2. **Part 2 ($\delta$-Free Persistent Everywhere $\gamma$-Nash Failure):**
   Under the same game assumptions + `NonMinimaxMargin G π₂ vStar β` + `0 ≤ δ < 1`, for every `h` with `RewardConsistent G h`, there exist `ρ₁, ρ₂` such that:
   `(G.normalizedValue (pointPriorOf (p2AsOppGen π₂)) ρ₁ δ h - G.normalizedValue (pointPriorOf (p2AsOppGen π₂)) π₁ δ h) + (G₂.normalizedValue (pointPriorOf (p1AsOppGen π₁)) ρ₂ δ (toP2Gen h) - G₂.normalizedValue (pointPriorOf (p1AsOppGen π₁)) π₂ δ (toP2Gen h)) ≥ β`.
3. **Part 3 (One-Step Escape from Any Fixed Countable Meta-Prior):**
   `∀ m n [NeZero m] [NeZero n] G G₂ vStar pureFloor S O hO metaW hW_pos hW_sum δ ε₁ ε₂ λ hλ0 hλ1 π₁`,
   zero-sum `G, G₂`, `p_sec, q_sec`, `hpf : ∀ b, ∃ a, pureFloor ≤ (G.payoff a b : ℝ)`, `0 < pureFloor - vStar`, `0 ≤ δ < 1`, `0 ≤ ε₁`, `0 < ε₂`, `λ ≤ ε₂ * (1 - δ)`, `λ < pureFloor - vStar`, `ε₁ + ε₂ < (1 - δ) * ((pureFloor - vStar) - λ)`, `EpsOptimalOnPathGame G (metaPrior S O hO metaW hW_sum) δ ε₁ π₁` →
   - `(∃ O* hO* T₁, S.completion2 O* T₁ = p1AsOppGen π₁)` **AND**
   - For **every** `O*, hO*, T₁` with `S.completion2 O* T₁ = p1AsOppGen π₁`, letting `π₂ := randBellmanPolicy G₂ (S.universalPrior2 O* hO*) δ λ hλ0 hλ1`:
     - **(3a)** `∀ g b, λ / (n : ℝ) ≤ (π₂ g b).toReal`,
     - **(3b)** `EpsOptimalGame G₂ (S.universalPrior2 O* hO*) δ ε₂ π₂`,
     - **(3c)** `(∀ k T, S.completion1 (O k) T ≠ p2AsOppGen π₂) ∧ (∀ w₁, ¬ DominatesKernelGame G (metaPrior S O hO metaW hW_sum) (p2AsOppGen π₂) w₁)`,
     - **(3d)** For every `RewardConsistent G h`, `∃ ρ₁ ρ₂`, sum of true regrets `≥ (pureFloor - vStar) - λ`.

---

## 3. Verified Proof Strategy (Incorporating All Red-Team Fixes)

1. **Stochastic Zero-Sum Transport (`RewardConsistent G h`):**
   - Prove `RewardConsistent G h → RewardConsistent G₂ (toP2Gen h)` and `toP2Gen (finiteChild G h a b) = finiteChild G₂ (toP2Gen h) b a`.
   - By induction on `k` (directly from `h`, no division by past likelihood!):
     `(1 - δ) * (G.finiteValue (pointPriorOf (p2AsOppGen π₂)) π₁ δ k h + G₂.finiteValue (pointPriorOf (p1AsOppGen π₁)) π₂ δ k (toP2Gen h)) = 1 - δ ^ k`.
   - Take `k → ∞`: `V₁ + V₂ = 1`.
2. **Part 2 ($\delta$-Free Regret Sum `≥ β`):**
   - Define `ρ₁ := fun u => PMF.pure (Classical.choose (hmargin (toP2Gen u)))` (best row at **every** continuation history `u`, not just root `h`!).
   - Induction on `k`: `(1 - δ) * G.finiteValue (pointPriorOf (p2AsOppGen π₂)) ρ₁ δ k h ≥ (1 - δ ^ k) * (vStar + β)`, hence `V₁(ρ₁, h) ≥ vStar + β`.
   - Similarly `ρ₂ := fun _ => q_sec` gives `V₂(ρ₂, toP2Gen h) ≥ 1 - vStar`.
   - Subtract `V₁(π₁, h) + V₂(π₂, toP2Gen h) = 1` → sum of regrets `≥ β`!
3. **Part 1 (Simultaneous Joint-Trajectory Merging):**
   - Under `DominatesKernelGame`, prove `0 < w₁ ≤ 1` (`w₁ ≠ ⊤`, `0 < w₁.toReal`) and `0 < w₂ ≤ 1` (`w₂ ≠ ⊤`, `0 < w₂.toReal`).
   - Independent conditional joint expectation `E^Q_t` along `π₁ × π₂`: every supported `h` is `RewardConsistent`, has `0 < π₁.historyMass h`, `0 < π₂.historyMass (toP2Gen h)`, `0 < G.evidence P₁ h`, `0 < G₂.evidence P₂ (toP2Gen h)`.
   - Telescoping KL bounds (using `P.total_le_one` so `evidence P [] ≤ 1`):
     - `∑_{t < CL} E^Q_t[TV(p2AsOppGen π₂, q₁)^2] ≤ ∑_{t < CL} E^Q_t[KL(π₂ ‖ q₁)] ≤ log(1 / w₁.toReal)`,
     - `∑_{t < CL} E^Q_t[TV(p1AsOppGen π₁, q₂)^2] ≤ ∑_{t < CL} E^Q_t[KL(π₁ ‖ q₂)] ≤ log(1 / w₂.toReal)`.
   - **Single combined pigeonhole** over `C` blocks of length `L` on the **sum** `KL_1 + KL_2` (`C := ⌊(log(1/w₁) + log(1/w₂)) / η⌋ + 1`) yields a **single** supported on-path history `h_T` where **both** `L`-step expected TV² sums are `≤ η` (and in particular at `s = 0`, `TV(q₁(h_T), π₂(toP2 h_T)) ≤ √η`).
   - Root forced deviation `ρ₁ := forceAt h_T a* p_sec`: at `s = 0`, payoff loss vs `π₂` is `≤ TV(q₁(h_T), π₂(toP2 h_T)) ≤ √η`; at `s ≥ 1`, every successor with `0 < q₁(h_T, b)` has `0 < G.evidence P₁ (finiteChild G h_T a* b)` (opponent-likelihood evidence), so `p_sec` guarantees `≥ vStar` directly without off-path `value_transfer`.
   - Apply `value_transfer` ONLY to the **played** policies `π₁` and `π₂` along `E^Q_s` (`≤ √(L η) + δ^L`).
   - Combine with `V₁(π₁, h_T) + V₂(π₂, toP2Gen h_T) = 1`: `1 ≥ 1 + ((1 - δ) * β - (ε₁ + ε₂)) - 3√(L η) - 2δ^L > 1` — contradiction!
4. **Part 3 (Perturbed Bellman Contraction + Flattened Meta-Prior):**
   - Finite-horizon induction on `k`: `(1 - δ) * (G₂.finiteValue P₂ (bellmanPolicy G₂ P₂ δ) δ k g - G₂.finiteValue P₂ π₂ δ k g) ≤ λ / (1 - δ)` using `λ + (1 - λ) * δ * (λ / (1 - δ)) = λ * (1 - λ * δ) / (1 - δ) ≤ λ / (1 - δ)`.
   - Combine with `exists_exact_bayes_optimal` (`FiniteGames.lean`) → `EpsOptimalGame G₂ P₂ δ ε₂ π₂`.
   - `bellmanPolicy` is `PMF.pure b*` pointwise; `bestRow G hpf b*` gives `NonMinimaxMargin G π₂ vStar ((pureFloor - vStar) - λ)` (using `pureFloor ≤ 1` from `hpf` + `payoff_le_one`).
   - Flattened `metaPrior` weight sum `≤ ∑' k, metaW k ≤ 1` via `ENNReal.tsum_prod'` + `ENNReal.tsum_mul_left`; positive component weight `(k, T)` gives `DominatesKernelGame` witness `metaW k * weight T > 0`. Apply Part 1 and Part 2!

---

## 4. NonVacuity Requirements (Zero `sorry`)
On **3×3 Rock–Paper–Scissors** (`m = n = 3`, `vStar = 1/2`, `pureFloor = 1`, `Δ = 1/2`, `G₂ = G`):
1. **Positive `β = 0` Shared-Oracle (`O₁ = O₂`) Contrast Witness:** Concrete `S : ReflectiveOracleSystemGen 3 3`, shared oracle `O`, `π₁ = π₂ = unif_3` achieving mutual GoT + exact 0-Nash.
2. **Positive-Margin Part 1 & Part 2 Witness:** `P₁ = pointPriorOf unif_3`, `π₁ = unif_3`, `P₂ = pointPriorOf (const 0)`, `π₂ = λ`-perturbed best response (`λ = 1/32`, `δ = 1/2`, `ε₁ = ε₂ = 1/16`, `β = 15/32`).
3. **Part 3 Non-Constant Varying Oracle Family Witness:** Concrete `S : ReflectiveOracleSystemGen 3 3`, **genuinely varying** `O : ℕ → S.Oracle` (e.g., `O 0` and `O (k+1)` have distinct first-round perturbed kernels `u + d` and `u - d` whose dyadic meta-mixture averages to `unif_3` on `[]`, and uniform thereafter), `metaW k := (1/2)^(k+1)`, `π₁ = unif_3`, verifying all hypotheses of Part 3.
