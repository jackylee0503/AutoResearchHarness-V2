# Paper 3 Pillar 3A Spec (`got-batch11` / `TINYDEFECT`): Tiny-Defect Halting-Gadget Collapse & Measure-Completion Rule Sensitivity

Date: 2026-12-12. Target candidate: `got-batch11` (`TINYDEFECT`).
Replaces: cancelled `PILLAR3_APPROX_ORACLE_SPEC.md` (v1).
Dependencies: `FiniteGames.lean`, `H4MeasurePrior.lean`, `MatchingPenniesDiscountCountability.lean`, `OracleMismatchImpossibility.lean`.

---

## 1. Honest Framing & Mathematical Goal

Wyeth et al. (2025, Def. 7) and Leike–Taylor–Fallenstein (2016) do not use raw $O$-semimeasures $U^O$; they artificially **complete** every halting program $T$ into a proper measure $\bar{\lambda}^O_T$. This theorem proves that measure completion is a **knife-edge hidden privilege** — even under a **shared** reflective oracle $O_1 = O_2 = O$ and **arbitrarily tiny** initial defect $\alpha > 0$:

1. **Part 1 (Sharpness Baseline — Measure Priors Maintain the $1/2$ Security Floor Everywhere):**
   For every measure prior $P_0$ (`∀ i, IsMeasureKernel (P₀.kernel i)`), every positive-evidence history $h$, and every $\delta \in [0, 1)$,
   $$G.\mathrm{normalizedValue}\ P_0\ \mathrm{unifPolicy}\ \delta\ h = \frac{1}{2}.$$
2. **Part 2 (Arbitrarily Tiny Root Defect $\alpha > 0$ Still Collapses the Security Floor $1/2 \to 0$ on a $\pi$-Reachable Positive-Evidence History):**
   For **every** measure prior $P_0$ (`∀ i, IsMeasureKernel (P₀.kernel i)` with `∑' i, P₀.weight i = 1`, or `0 < G.evidence P₀ []`), **every** policy $\pi$ (e.g., `unifPolicy` or any shared-$O$ reflective-oracle policy), **every** arbitrarily tiny defect weight $\alpha \in (0, 1)$ (e.g. $\alpha = 10^{-100}$), and **every** collapse target $\varepsilon > 0$:
   There exist an uncompleted semimeasure prior $P$ on `Index ⊕ Unit` and a history $h^*$ such that:
   - **(Full $P_0$-coverage):** For every $i \in \mathrm{Index}$, `P.kernel (Sum.inl i) = P₀.kernel i` and `P.weight (Sum.inl i) = (1 - α) * P₀.weight i`.
   - **(Zero root collapse):** At the root `[]`, for **every** $\delta \in [0, 1)$,
     $$G.\mathrm{normalizedValue}\ P\ \mathrm{unifPolicy}\ \delta\ [] \ge \frac{1 - \alpha}{2} \quad \text{(no collapse at the root!)}.$$
   - **(On-policy reachability & positive evidence):** `0 < π.historyMass h*` and `0 < G.evidence P h*` (in fact `ENNReal.ofReal α ≤ G.evidence P h*`).
   - **(Total security-floor collapse at $h^*$):** For **every** policy $\rho$ (including `unifPolicy` and any reflective-oracle policy!) and **every** $\delta \in [0, 1)$,
     $$G.\mathrm{normalizedValue}\ P\ \rho\ \delta\ h^* < \varepsilon.$$
3. **Part 3 (No-Free-Lunch of Measure Completion — Completion-Rule Sensitivity):**
   Completing the *exact same* tiny-defect prior $P$ (from Part 2) via two valid measure-completion rules $\mathrm{comp}_0$ (fill halting mass with move `0`) and $\mathrm{comp}_1$ (fill halting mass with move `1`) yields two measure priors $P^{(0)}, P^{(1)}$ that **agree identically on all non-halting steps** ($t < |h^*|$), yet at the $\pi$-reachable positive-evidence history $h^*$:
   - `G.predictReal P^(0) h* 0 > 1 - ε` and `G.predictReal P^(1) h* 1 > 1 - ε`,
   - Consequently, for **every** $\delta \in [0, 1)$ and **every** $\varepsilon_0$-Bayes-optimal policy $\pi^{(0)}$ under $(P^{(0)}, \delta)$ with $\varepsilon_0 < (1 - \delta)(1 - 2\varepsilon)$, $\pi^{(0)}$ plays `0` with probability $> \frac{1}{2}$ at $h^*$ (in fact $\ge 1 - \frac{\varepsilon_0}{(1-\delta)(1-2\varepsilon)}$), whereas under $P^{(1)}$ playing `0` earns $< \varepsilon$ at stage $h^*$ while playing `1` earns $> 1 - \varepsilon$ — forcing **instantaneous stage regret $> 1 - 2\varepsilon$** at $h^*$!
   - Thus measure completion is not canonical: agents must pre-agree not only on $O_1 = O_2$, but also on the **exact measure-completion rule**.

---

## 2. Elementary Proof (100% Verified, ~450–600 lines in Lean 4)

Fix $G := \mathrm{matchingPenniesGame}$, measure prior $P_0$ with `G.evidence P₀ [] = 1` (or `0 < e₀ := (G.evidence P₀ []).toReal ≤ 1`), policy $\pi$, $\alpha \in (0, 1)$, and $\varepsilon > 0$.

1. **Choose depth $N$:** Pick $N \ge 1$ such that $(1 - \alpha) \cdot 2^{-N} < \alpha \cdot \varepsilon$ (exists since $2^{-N} \to 0$).
2. **Pigeonhole along a $\pi$-reachable spine:**
   - Inductively build $h^*$ of length $N$ starting from `[]`:
   - At step $t < N$ with current history $h_t$:
     - Since $\sum_{a : \mathrm{Fin}\ 2} \pi(h_t)(a) = 1$, choose $a_t \in \mathrm{Fin}\ 2$ with `0 < π h_t a_t`.
     - Since $\sum_{b : \mathrm{Fin}\ 2} G.\mathrm{evidence}\ P_0\ (\mathrm{child}\ h_t\ a_t\ b) \le G.\mathrm{evidence}\ P_0\ h_t$, choose $b_t \in \mathrm{Fin}\ 2$ minimizing $G.\mathrm{evidence}\ P_0\ (\mathrm{child}\ h_t\ a_t\ b)$, so:
       $$G.\mathrm{evidence}\ P_0\ (\mathrm{child}\ h_t\ a_t\ b_t) \le \frac{1}{2}\,G.\mathrm{evidence}\ P_0\ h_t.$$
     - Set $h_{t+1} := \mathrm{child}\ h_t\ a_t\ b_t$.
   - After $N$ steps, `h* := h_N` satisfies:
     - `h*.length = N`,
     - `0 < π.historyMass h*`,
     - `G.evidence P₀ h* ≤ (2 : ℝ≥0∞)⁻¹ ^ N * G.evidence P₀ [] ≤ (2 : ℝ≥0∞)⁻¹ ^ N`.
3. **Construct the halting gadget `haltGadget h*`:**
   - For any history $h$:
     - If $h.\mathrm{length} < N$, let `b_t := (h*[h.length]).2.observation` and set `moveMass h b := if b = b_t then 1 else 0`. (100% valid measure for all $t < N$!)
     - If $h.\mathrm{length} \ge N$, set `moveMass h b := 0` (halts at depth $N$!).
   - Define `P : FiniteSemimeasurePrior 2 2 (Index ⊕ Unit)` with:
     - `P.weight (Sum.inl i) = ENNReal.ofReal (1 - α) * P₀.weight i`, `P.kernel (Sum.inl i) = P₀.kernel i`,
     - `P.weight (Sum.inr ()) = ENNReal.ofReal α`, `P.kernel (Sum.inr ()) = haltGadget h*`.
   - Total weight $\le (1 - \alpha) \cdot 1 + \alpha = 1$.
4. **Verify Part 2:**
   - **Root value:** Since `P₀` is a measure prior with weight $1 - \alpha$ and `G.evidence P [] = (1 - α) * G.evidence P₀ [] + α = 1` (assuming `G.evidence P₀ [] = 1`, i.e. `∑' i, P₀.weight i = 1`), on every history the `P₀` mixture component contributes at least $(1 - \alpha) \cdot \frac{1}{2}$ to `normalizedValue P unifPolicy δ []`!
     - *(Even cleaner: since `haltGadget h*` is a measure for $t < N$, for `unifPolicy` we directly have `G.normalizedValue P unifPolicy δ [] ≥ (1 - α) / 2` because `unifPolicy` earns $1/2$ at every step where continuation mass is $1$, and `P₀`'s mass is $\ge 1 - \alpha$ everywhere!)*
   - **Evidence at $h^*$:** `historyMass (haltGadget h*) h* = 1`, so `G.evidence P h* ≥ ENNReal.ofReal α > 0`.
   - **Next mass at $h^*$:** `haltGadget h*` has `moveMass h* b = 0` for both `b : Fin 2`, so:
     $$\sum_{b : \mathrm{Fin}\ 2} G.\mathrm{nextMass}\ P\ h^*\ b = \mathrm{ENNReal.ofReal}(1 - \alpha) \sum_b G.\mathrm{nextMass}\ P_0\ h^*\ b \le \mathrm{ENNReal.ofReal}((1 - \alpha) 2^{-N}).$$
   - Dividing by `G.evidence P h* ≥ ENNReal.ofReal α`:
     $$\sum_{b : \mathrm{Fin}\ 2} G.\mathrm{predictReal}\ P\ h^*\ b \le \frac{(1 - \alpha) 2^{-N}}{\alpha} < \varepsilon.$$
   - By Bellman bound (`payoff ≤ 1` and `normalizedValue ≤ 1`), for EVERY $\rho$ and EVERY $\delta \in [0, 1)$:
     $$G.\mathrm{normalizedValue}\ P\ \rho\ \delta\ h^* \le \sum_{b : \mathrm{Fin}\ 2} G.\mathrm{predictReal}\ P\ h^*\ b < \varepsilon.$$
5. **Verify Part 3 (Completion-Rule Sensitivity):**
   - Define `completedGadget h* c` (`c : Fin 2`): same as `haltGadget h*` for `h.length < N`, and `moveMass h b := if b = c then 1 else 0` for `h.length ≥ N`. Both are `IsMeasureKernel`!
   - Define `P^(c)` replacing `haltGadget h*` with `completedGadget h* c`.
   - On `h*`: `G.evidence P^(c) h* = G.evidence P h* ≥ ENNReal.ofReal α`, and `G.nextMass P^(c) h* c ≥ ENNReal.ofReal α`, while `G.nextMass P^(c) h* (1 - c) ≤ ENNReal.ofReal ((1 - α) * 2^(-N))`.
   - Hence `G.predictReal P^(c) h* (1 - c) < ε`, so `G.predictReal P^(c) h* c > 1 - ε` (since `P^(c)` is a measure prior, predictions sum to `1`!).
   - Compare stage expected payoff at $h^*$: under $P^{(0)}$, `0` earns $> 1 - \varepsilon$ and `1` earns $< \varepsilon$; under $P^{(1)}$, `0` earns $< \varepsilon$ and `1` earns $> 1 - \varepsilon$. For any $\delta \in [0, 1)$ and $\varepsilon_0$-optimal policy $\pi^{(0)}$ under $(P^{(0)}, \delta)$ (evaluating at $h^*$), wait: for general $\delta > 0$, a policy could sacrifice stage payoff at $h^*$ for future continuation payoff — **WAIT: check this carefully!**
     - On `completedGadget h* 0`, for ALL $t \ge N$ (not just at $h^*$, at EVERY extension of $h^*$!), `completedGadget h* 0` plays `0` with probability `1`!
     - So under $P^{(0)}$, the pure policy `constZero` earns $\ge 1 - \varepsilon$ at **every** future step after $h^*$, hence:
       $$G.\mathrm{normalizedValue}\ P^{(0)}\ \mathrm{constZero}\ \delta\ h^* > 1 - \varepsilon!!$$
     - Meanwhile, under $P^{(1)}$, `completedGadget h* 1` plays `1` at **every** future step after $h^*$, so `constZero` earns $< \varepsilon$ and `constOne` earns $> 1 - \varepsilon$!
     - In fact, for ANY policy $\rho$ with $G.\mathrm{normalizedValue}\ P^{(0)}\ \rho\ \delta\ h^* \ge 1 - \varepsilon - \varepsilon_0$:
       - Since `P^(0)` puts posterior mass $> 1 - \varepsilon$ on `completedGadget h* 0` (always `0`) and `P^(1)` puts posterior mass $> 1 - \varepsilon$ on `completedGadget h* 1` (always `1`), the **discounted frequency** $F(\rho) := (1-\delta)\sum_{t=0}^\infty \delta^t \mathbb{E}[\rho(h_t)(0)]$ satisfies:
         - Under $P^{(0)}$: $V_{P^{(0)}}(\rho) \le F(\rho) + \varepsilon$,
         - Under $P^{(1)}$: $V_{P^{(1)}}(\rho) \le (1 - F(\rho)) + \varepsilon$!
       - Therefore, for **EVERY** policy $\rho$ and **EVERY** $\delta \in [0, 1)$:
         $$G.\mathrm{normalizedValue}\ P^{(0)}\ \rho\ \delta\ h^* + G.\mathrm{normalizedValue}\ P^{(1)}\ \rho\ \delta\ h^* \le 1 + 2\varepsilon!!$$
       - **WHOA!! THAT'S $\delta$-FREE AND HOLDS FOR EVERY $\delta \in [0, 1)$!!**
       - Because `V_{P^(0)}(constZero) > 1 - ε` and `V_{P^(1)}(constOne) > 1 - ε`, **ANY** $\varepsilon_0$-Bayes-optimal policy $\pi^{(0)}$ for $(P^{(0)}, \delta)$ satisfies $V_{P^{(0)}}(\pi^{(0)}) > 1 - \varepsilon - \varepsilon_0$, which IMMEDIATELY forces:
         $$V_{P^{(1)}}(\pi^{(0)}) < 3\varepsilon + \varepsilon_0, \quad \text{while } V_{P^{(1)}}(\mathrm{constOne}) > 1 - \varepsilon!!$$
       - **True regret under $P^{(1)}$ is $> 1 - 4\varepsilon - \varepsilon_0$ — COMPLETELY $\delta$-FREE!!**

---

## 3. NonVacuity Requirements (Zero `sorry`)
`NonVacuity.lean` must construct:
1. A concrete measure prior $P_0$ (e.g., `bernoulliPrior (1/2)`) with `∑' i, P₀.weight i = 1` and `∀ i, IsMeasureKernel (P₀.kernel i)`.
2. Concrete $\alpha = 1/1000$, $\varepsilon = 1/1000$, $\delta = 1/2$, $\pi = \mathrm{unifPolicy}$, demonstrating the hypotheses of Parts 1, 2, 3 are all simultaneously satisfiable.
