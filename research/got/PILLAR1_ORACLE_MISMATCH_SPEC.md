# Paper 3 Pillar 1 Spec: Sharp Quantitative Oracle-Mismatch Impossibility ($O_1 \ne O_2$)

Date: 2026-12-11 (Revised after Opus High adversarial red-team).
Target candidate: `got-batch10` (`ORACLEMISMATCH`).
References: Oakes (1985), Dawid (1985), Kalai–Lehrer (1993), Nachbar (1997, 2005), Foster–Young (2001), Fallenstein–Taylor–Christiano (2015), Leike–Taylor–Fallenstein (2016), Leike (2016), Wyeth–Hutter–Leike–Taylor (2025, Def. 7 & App. C, l.1803–1816).

---

## 1. Honest Framing & Mathematical Goal

This theorem establishes **sharp, quantitative, $\delta$-free** impossibility for any universal-mixture agent in 2×2 Matching Pennies (formalizing and sharpening Nachbar/Foster–Young with an explicit round bound), and instantiates it via Wyeth et al. (2025) App. C ("Reflectivity on subsets", l.1803–1816) to show that breaking the shared-oracle assumption ($O_1 = O_2$) immediately re-exposes any $O_1$-agent to full Grain-of-Truth and $\varepsilon$-Nash collapse.

Let $G := \mathrm{matchingPenniesGame}$ (`payoff a b = if a = b then 1 else 0`, `FiniteOpponentSemimeasure 2 2` is simultaneous-move / action-independent).
Let $P_1 : \mathrm{FiniteSemimeasurePrior}\ 2\ 2\ \mathrm{Index}$ satisfy `∀ i, IsMeasureKernel (P₁.kernel i)`.
Let $\pi_1 : \mathrm{Policy}\ (\mathrm{Fin}\ 2)\ (\mathrm{Fin}\ 2)$ be any PMF-valued policy.
Define the deterministic **myopic stage exploiter** $\pi_2 : \mathrm{History}\ (\mathrm{Fin}\ 2)\ (\mathrm{Fin}\ 2) \to \mathrm{Fin}\ 2$ by:
$$\pi_2(h) := \begin{cases} 1 & \text{if } (\pi_1(h)(0)).\mathrm{toReal} \ge \frac{1}{2}, \\ 0 & \text{otherwise.} \end{cases}$$

### Unconditional Game-Theoretic Core (Parts 1–3, zero oracle axioms):
1. **(Stage Exploitation):** At every history $h$, $\pi_2(h)$ maximizes Player 2's immediate stage payoff $1 - u_1(a, b)$ against $\pi_1(h)$, earning $\ge \frac{1}{2}$ (and capping Player 1's stage payoff at $\le \frac{1}{2}$). *(Note: $\pi_2$ is a myopic stage best response, not necessarily a repeated-game best response when $\pi_1$ conditions on Player 2's past actions.)*
2. **(Persistent $\varepsilon$-Nash Failure):** Against $\pi_2$, at **every** history $h$ and **every** $\delta \in [0, 1)$, Player 1's true normalized discounted value under $\pi_1 \times \pi_2$ is $\le \frac{1}{2}$, while copying $\pi_2$ earns $1$. Hence Player 1's true regret is $\ge \frac{1}{2}$ everywhere: $(\pi_1, \pi_2)$ is never a $\gamma$-Nash equilibrium for any $\gamma < \frac{1}{2}$.
3. **(Sharp $\delta$-Free, $w$-Free Grain-of-Truth Collapse — Part 3\*):**
   Suppose $P_1$ dominates $\mathrm{ofPureOpponent}\ \pi_2$ on $\pi_2$-consistent histories with constant $w \in (0, 1]$ (in particular, if $\exists i,\; P_1.\mathrm{weight}\ i = w > 0 \land P_1.\mathrm{kernel}\ i = \mathrm{ofPureOpponent}\ \pi_2$).
   - **(3a — All-positive-evidence $\varepsilon$-optimality, sharp $\varepsilon < \frac{1}{2}$, $\delta$-free!):**
     For **every** $\delta_1 \in [0, 1)$ and **every** $0 \le \varepsilon < \frac{1}{2}$, there exists a positive-evidence history $h_T$ (of **explicitly bounded length** $T \le C(L, w, \varepsilon)$) and a policy $\rho$ (copying $\pi_2$ for $L$ steps) such that:
     $$G.\mathrm{normalizedValue}\ P_1\ \rho\ \delta_1\ h_T > G.\mathrm{normalizedValue}\ P_1\ \pi_1\ \delta_1\ h_T + \varepsilon.$$
     Hence no $\varepsilon$-Bayes-optimal policy (at all positive-evidence histories, Leike-style) with $\varepsilon < \frac{1}{2}$ can have $\pi_2$ dominated by $P_1$. *(Sharpness: $\pi_1 = \mathrm{unif}$ against $P_1 = \delta_{\equiv 1}$ achieves exact regret $\frac{1}{2}$, so $\frac{1}{2}$ is tight for every $\delta_1 \in [0, 1)$!)*
   - **(3b — On-policy $\pi_1$-reachable $\varepsilon$-optimality, $\varepsilon < \frac{1 - \delta_1}{2}$):**
     For **every** $\delta_1 \in [0, 1)$ and **every** $0 \le \varepsilon < \frac{1 - \delta_1}{2}$ (in particular $\varepsilon = 0$, i.e. `ExactlyOptimal`), there exists a **$\pi_1$-reachable** positive-evidence history $h_T$ (`0 < π₁.historyMass h_T ∧ 0 < G.evidence P₁ h_T`) and $\rho_{\mathrm{dev}}$ (`forceAt h_T (π₂ h_T) ρ_unif`) such that:
     $$G.\mathrm{normalizedValue}\ P_1\ \rho_{\mathrm{dev}}\ \delta_1\ h_T > G.\mathrm{normalizedValue}\ P_1\ \pi_1\ \delta_1\ h_T + \varepsilon.$$

### Part 4: Axiomatic `ReflectiveOracleSystem` Mismatch Corollary ($O_1 \ne O_2$)
In any `ReflectiveOracleSystem` satisfying Wyeth et al. (2025) App. C pair-extension (applying App. C, l.1803–1816 to two never-halting programs $A = \{T_1, T_2\}$: for any two measure kernels $\mu_1, \mu_2$, there exist a reflective oracle $O_2$ and programs $T_1, T_2$ with $\bar\lambda^{O_2}_{T_1} = \mu_1$ and $\bar\lambda^{O_2}_{T_2} = \mu_2$):
- For **every** reflective oracle $O_1$, **every** $\delta_1 \in [0, 1)$, and **every** $\varepsilon$-Bayes-optimal policy $\pi_1$ under $\xi^{O_1}$ ($\varepsilon < \frac{1}{2}$ at all positive-evidence histories, or $\varepsilon < \frac{1-\delta_1}{2}$ on $\pi_1$-reachable histories), there exists a reflective oracle **$O_2 \ne O_1$** such that:
  - $\pi_1 \in \mathrm{supp}(\xi^{O_2})$ (Player 2's prior covers $\pi_1$),
  - $\pi_2 \in \mathrm{supp}(\xi^{O_2}) \setminus \mathrm{supp}(\xi^{O_1})$ (Player 1 loses Grain of Truth about $\pi_2$),
  - $(\pi_1, \pi_2)$ never reaches $\gamma$-Nash for any $\gamma < \frac{1}{2}$.

---

## 2. Elementary Proof of Part 3a (Sharp $\varepsilon < \frac{1}{2}$, $\delta$-free, Quantitative Bound)

Fix $\delta_1 \in [0, 1)$, $0 \le \varepsilon < \frac{1}{2}$, and dominance constant $w \in (0, 1]$ (`∀ h, G.historyMass (ofPureOpponent π₂) h = 1 → w ≤ G.evidence P₁ h`).
1. **Choose parameters:** Let $\Delta := \frac{1}{2} - \varepsilon > 0$. Choose $L \ge 1$ with $\delta_1^L < \frac{\Delta}{4}$ (for $\delta_1 = 0$, take $L = 1$). Choose $\eta > 0$ with $2^L \cdot \eta < \frac{\Delta}{4}$.
2. **Uniform-action tree expectation `E^unif_t`:** Define `E^unif_0 h f = f h` and `E^unif_{t+1} h f = (1/2) * E^unif_t (h ++ [(0, percept 0 (π₂ h))]) f + (1/2) * E^unif_t (h ++ [(1, percept 1 (π₂ h))]) f`.
3. **Telescoping log bound:** On every $\pi_2$-consistent history $h$, $0 < w \le \mathrm{evidence}(h) \le 1$, and $p(h) := G.\mathrm{predictReal}\ P_1\ h\ (\pi_2\ h) = \mathrm{evidence}(h^+) / \mathrm{evidence}(h) \ge w > 0$. By $1 - x \le -\log x$:
   $$\sum_{t=0}^{C L - 1} \mathbb{E}^{\mathrm{unif}}_t[\,1 - p\,] \le \mathbb{E}^{\mathrm{unif}}_{CL}\left[\log \frac{\mathrm{evidence}([])}{\mathrm{evidence}(h_{CL})}\right] \le \log \frac{1}{w}.$$
4. **Explicit round bound via pigeonhole:** Take $C := \lfloor (\log(1/w)) / \eta \rfloor + 1$. By pigeonhole over blocks $c < C$ and finite convex averaging over `E^unif_{cL}`, there exists a $\pi_2$-consistent history $h_T$ of length $T = c L < C L$ (hence $0 < w \le G.\mathrm{evidence}\ P_1\ h_T$) with:
   $$\sum_{s=0}^{L-1} \mathbb{E}^{\mathrm{unif}}_s(\cdot \mid h_T)[\,1 - p\,] \le \eta.$$
5. **Per-path error bound (`2^L * η`):** Every action sequence $(a_0, \dots, a_{s-1}) \in (\mathrm{Fin}\ 2)^s$ (`s < L`) has weight $2^{-s} \ge 2^{-L}$ under `E^unif_s`, so for **EVERY** $\pi_2$-consistent extension $u$ of $h_T$ at depth $s < L$:
   $$1 - p(u) \le 2^s \cdot \mathbb{E}^{\mathrm{unif}}_s(\cdot \mid h_T)[\,1 - p\,] \le 2^L \cdot \eta!$$
   *(Even simpler: summing over depth $s < L$ along ANY policy $\rho$'s trajectory gives $\sum_{s=0}^{L-1} \mathbb{E}^{\rho}_s[1 - p] \le 2^L \cdot \eta$!)*
6. **Value comparison at $h_T$:**
   - **Upper bound on $\pi_1$:** Along $\pi_1$'s depth-$L$ tree from $h_T$, every on-$\pi_2$ stage earns $\le \frac{1}{2}$ and off-$\pi_2$ probability sums to $\le 2^L \eta$, so:
     $$G.\mathrm{normalizedValue}\ P_1\ \pi_1\ \delta_1\ h_T \le \frac{1}{2} + \frac{1}{2}\delta_1^L + 2^L \eta.$$
   - **Lower bound on $\rho_{\mathrm{copy}}$ (copy $\pi_2$ for $L$ steps):** Along $\rho_{\mathrm{copy}}$'s depth-$L$ tree from $h_T$, every on-$\pi_2$ stage earns $1$ and off-$\pi_2$ probability sums to $\le 2^L \eta$, so:
     $$G.\mathrm{normalizedValue}\ P_1\ \rho_{\mathrm{copy}}\ \delta_1\ h_T \ge (1 - \delta_1^L) - 2^L \eta.$$
   - **Gap:**
     $$V(\rho_{\mathrm{copy}}) - V(\pi_1) \ge \left(\frac{1}{2} - \frac{3}{2}\delta_1^L - 2 \cdot 2^L \eta\right) > \frac{1}{2} - \Delta = \varepsilon!$$

*(Part 3b uses the exact same proof with `E^{\pi_1}_t` and `ρ_dev = forceAt h_T (π₂ h_T) ρ_unif`, giving `h_T` on `π₁`'s support with sharp threshold `ε < (1 - δ₁) / 2`.)*


---

## 3. Axiomatic `ReflectiveOracleSystem` Interface (Anti-Weak-Corollary Check)

To connect the game-theoretic theorem cleanly to reflective oracles while keeping `NonVacuity.lean` `sorry`-free:
- `structure ReflectiveOracleSystem` specifies:
  - `Prog : Type` (countable program space),
  - `Oracle : Type`,
  - `IsReflective : Oracle → Prop`,
  - `completion : Oracle → Prog → FiniteOpponentSemimeasure 2 2`,
  - `completion_isMeasure : ∀ O T, IsReflective O → IsMeasureKernel (completion O T)`,
  - `universalPrior : (O : Oracle) → IsReflective O → FiniteSemimeasurePrior 2 2 Prog` with `kernel = completion O` and `∀ T, 0 < weight T`,
  - `pair_extension` (Wyeth et al. 2025 App. C applied to two never-halting programs $A = \{T_1, T_2\}$): for any two measure kernels $\mu_1, \mu_2$, there exist $O$ with `IsReflective O` and $T_1, T_2 \in \mathrm{Prog}$ such that `completion O T_1 = μ_1` and `completion O T_2 = μ_2`.
- **Important positioning for Paper 3:**
  - The core game-theoretic engine (Parts 1–3) has **NO** oracle axioms at all — it is a 100% unconditional Lean 4 theorem about **every** measure prior `P₁` and **every** `ε`-Bayes-optimal policy `π₁`!
  - Part 4 instantiates Parts 1–3 on any `ReflectiveOracleSystem` satisfying Wyeth App. C, proving `∀ O₁, ∃ O₂, O₂ ≠ O₁ ∧ ...` with `NonVacuity.lean` exhibiting a concrete inhabitant.
