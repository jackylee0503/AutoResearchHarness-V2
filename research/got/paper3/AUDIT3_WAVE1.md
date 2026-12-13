# AUDIT3 — independent statement audit, continuation wave 1 (2026-12-13)

Reviewer: a separate agent outside the proof-author chain. Read-only; this audit covers statements only. Proofs are
machine-checked and were not re-checked. Lean: `lean_proj/Library/GrainOfTruth/Games/{PathMeasure, StoppingEnergy,
EndpointRate, TieNonVacuity, SamplerTarget, SamplerInterface, SemanticBridge, LiteralS2A, MutualFinite}.lean`,
plus `OracleLayer`, `OracleConditional` and `FiniteGames` for definitions. Reference: CONTINUATION_ORDER.md, which
sets targets Cor 4.2, F, E+, G1, G2, T, S1 and S2.

**Bottom line:** no MAJOR finding. Every headline Prop says what its ledger row claims, and no conditional premise
smuggles in its conclusion. `SamplerAlgebra` has only closure and semantic laws. `KFG` is exactly Fan–Glicksberg and
is true. `IsReflective` is the Fallenstein–Taylor–Christiano (FTC) definition. Three caveats should be visible in the
ledger and paper:
1. **T is not shown non-vacuous.** `TSAMPNV` inhabits the interface but never together with `Optimal S δ`.
2. **T covers ε = 0 only.** The order's T has general ε with targets in [ε+κ, 1−ε−κ].
3. **G1-fin's class is substantially narrower** than "finite constant-sum games with payoffs in [0,1]" (made precise below).

## Per headline
| headline | claim | verdict | exact issue / note |
|---|---|---|---|
| `Paper3.PathMeasure.path_measure_corollaries` | Cor 4.2, F a.s., E1+ a.s. | MATCH | **Construction models actual play.** `pathMeasure := Kernel.trajMeasure (Measure.dirac (0,0)) (stepKernel π σ)`; coordinate 0 is a dummy. `histOf ω n` reads coordinates `j+1`, j < n, and `histFin n x` does the same on `Iic n`. Therefore `stepKernel n` draws coordinate n+1, which is round n, from the history of rounds 0..n−1. `stepLaw := (π h).bind fun a => (σ h).map fun b => (a,b)` is the independent product (`step_mass`: `= π h a * σ h b`). Percepts come from `matchingPenniesGame.percept`, so every path history is reward-consistent. The private `lintegral_path_sum` proves `∫ Σ_{j<k} f(H_j) dℙ = pathSum … k []`, so the path law agrees with the `pathSum` recursion used by every finite bound. **Conjuncts.** (a) `ε < (1-δ)/2 → ∀ᵐ ω, {n \| (π (histOf ω n) 1).toReal ≠ 1/2}.Finite` is Cor 4.2. (b) every ε: `max 0 ((1-δ)*\|σ(1\|H_n)−½\| − ε) → 0`. (c) ε=0: `σ(1\|H_n) → 1/2`. (d) `ε=(1-δ)/2`: `π(1\|H_n) → 1/2`. All are convergence statements, not eventual equality, as the order requires. **Minor.** (i) The true opponent is given as a PMF policy `σ` (`kernelOfPMF σ`). This is equivalent to an `IsMeasureKernel ν` and loses no generality. (ii) Matching pennies only. The order's "reuse that path measure for G" is not done. |
| `Paper3.StoppingEnergy.stopping_energy` | G2 | MATCH (minor) | (i) holds for **any** π: `pathSum (simGap P ν π δ ·)^2 k [] ≤ log(1/w)/(2(1-δ))`, with `simGap = \|V_P(π;h) − V_ν(π;h)\|` on normalized values. This is the order's `E Σ D² ≤ ln(1/w)/(2b)`. (ii) F with `((1-δ)^2 + 1/(1-δ))`, i.e. b² + b⁻¹. (iii) ε=0 with `(1 + 1/(1-δ)^3)`. Both constants are as the order requires. **Weaker than the order:** the order says G2 "improves b⁻² to b⁻¹ **in G1**". No two-player or finite-game version with `2(b²+b⁻¹) ln(1/(w₁w₂))` is stated, so G1-with-b⁻¹ stays OPEN. The optional L² triangle bound `(b+b^{-1/2})²` is not attempted. |
| `Paper3.EndpointRate.endpoint_rate` | E+ | MATCH (minor) | `∀ δ w, 0≤δ<1, 0<w<1 → ∃ π μ ν`, with the full E2 hypothesis package: full-support μ and π, `ThresholdHalf π ν`, dominance `ofReal w`, best constant < 1 (`∃ h, mass ν h = 1 ∧ evidence < 1`), and global `(1-δ)/2`-optimality. The rate is `∃ c>0, ∃ K, ∀ k ≥ K, c*k/log(k+2) ≤ ntCount ν π k`, and `δ = 0 → ntCount = k`. No converse is claimed. Minor: (i) `ntCount` is the **expected** count. E2 gave a deterministic count on every path; here no per-path count is stated. (ii) c and K are existential, and their dependence on δ and w is implicit. |
| `Paper3.TieNonVacuity.tie_nonvacuity` | NVA3 | MATCH (minor) | It meets R literally: ∀δ, two components, each weight `½ ∈ (0,1)`, `w = ½ < 1`, binding `evidence = w·mass` at the non-root `child [] 0 1`, ε = 0 < b/2, and count `= 1` for every k ≥ 1. **Degenerate in the same way as NVA12.** The predictive is fair at every positive-evidence history (`predict_half`), so every policy is exactly optimal. The root non-tie π(1\|[]) = 1/4 is chosen, not forced. ν = `kernel 1` is one of the prior's components. The docstring's "NOT the prior's mixture" and "distinct components" are true but are not Prop conjuncts. The Thm 4.1 bound (≈ 4 ln2 (1+b⁻⁴)) is far from binding, as the docstring admits. |
| `Paper3.SamplerTarget.sampler_moving_target` | T (conditional) | MATCH as a conditional (minor) | (a) `∀ T, Halts T, κ ≤ prob T h ≤ 1-κ, δ^L ≤ κ/4, Valid s → ∃ w>0, ∃ h, s <+: h ∧ h.length < s.length + detcapDepth 2 w 1 (1-κ) 0 L ∧ π(1\|h) = prob T h`. (b) `{π(1\|h) \| s <+: h} ∩ Ioo 0 1 = SO S`. **Weaker than the order:** (i) only exact optimality (`Optimal S δ` has no ε). The order's T uses targets in [ε+κ, 1−ε−κ]. (ii) The witness h is not asserted reward-consistent or of positive evidence, the same pattern as baseline A1/A2. In (b) the "⊆" direction is therefore trivial: `fixInput h agent` makes every π(1\|h) at any h, valid or not, a samplable constant. All content is in "⊇". (iii) The coordinate conversion the order asks for is absorbed into the fields `colKernel`/`dom`, which read the column machine on row-coordinate histories. |
| `Paper3.SamplerInterface.sampler_interface_inhabited` | TSAMPNV | MATCH (minor) | `∀ π, Nonempty (SamplerAlgebra π)`, witnessed by the term algebra `Tm` with pointwise `ev`, ties of `queryNot` answered ½, and `ζ = Σ 2^{-(code+1)} colKernel`. **Not trivial.** `Halts` cannot be `False`, because `agent_halts` and `queryNot_halts` are fields. `Mach` cannot be a singleton, because `agent_prob` and `queryNot_gt`/`queryNot_lt` conflict. **Conversion risk:** `SamplerInterface.SameO.SamplerAlgebra` is a textual duplicate of `SamplerTarget.SameO.SamplerAlgebra`. I diffed them and they are identical, but Lean treats them as **different types** and nothing links them. In the witness `Halts ≡ True`, so the completion semantics of `Halts` are not exercised. |
| `Paper3.SemanticBridge.semantic_bridge_of_kfg` | S1 | MATCH | `KFG → ∀ δ, 0 ≤ δ → δ < 1 → ReflectiveBridge δ`. Here `ReflectiveBridge δ := ∃ π (S : ThresholdSemantics π), GloballyOptimal S δ`. **KFG** (l.16–22) takes a Hausdorff (`T2Space`), locally convex topological vector space `E : Type`, K compact, convex and nonempty, F with nonempty convex values inside K, and a closed graph `{p \| p.1 ∈ K ∧ p.2 ∈ F p.1}`, and concludes `∃ x ∈ K, x ∈ F x`. That is exactly the Fan–Glicksberg theorem (closed graph implies closed values). It is true, standard, and restricted to universe 0. **ThresholdSemantics fields:** measure prior ζ; replay of s for \|u\| < \|s\|; the threshold law after s (`π<t ⇒ 1`, `π>t ⇒ 0`, free at equality); positive dominance weights. These match the order's S1 construction. `GloballyOptimal` is quantified only over positive-evidence h. This is harmless: `dom` with `s = h` gives `evidence ζ h ≥ wt h t > 0` at every reward-consistent h, so it is all-history optimality. Minor: the prior only needs total weight ≤ 1, where the order says "summing to one" (harmless). |
| `Paper3.LiteralS2A.reflective_oracle_exists` | S2A | MATCH | **Machine model.** A `Code` computes the next node from `encode (x, σ)`, where σ is the list of coin and answer bits so far. The node is a coin, an output, or a query `(Code, List Bool, ℚ)`. Divergence or a bad code means no halt (`hp = 0`). `hp` is the probability of halting with output b within n nodes: coin = average of the two branches, and a query is answered true with probability `O q`, independently per call. `outProb := ⨆ n, hp`, which is monotone and bounded in [0,1] for O ∈ [0,1] (proved as conjunct 1), so the real `⨆` is not junk. This is correctly "probability of halting with output b". **IsReflective** (l.61–64) requires `O q ∈ [0,1]`, `p < λ(1) ⇒ O = 1`, and `1−p < λ(0) ⇒ O = 0`. That is FTC 2015's definition for probabilistic oracle machines, with input x. Queries may name any `Code`, including the querying machine itself, so the statement is not a diagonalization-free toy. `KFG` here is a second copy, textually identical to `SemanticBridge.KFG` (diffed); it is a separate constant. |
| `Paper3.MutualFinite.mutual_finite` | G1-fin | MATCH for the stated class (minor, scope) | The bound `2((1-δ)^2 + 1/(1-δ)^2) log(1/(w₁w₂))` on `[b·saddleGap − ε₁ − ε₂]_+²` over the actual joint play `π₁ × p1AsOppGen π₂` is exact. Security certificates are at the same v. Dominance and optimality are stated in each player's own game. **Class restriction (exact):** G and G₂ must both be `RewardableZeroCounterGame` with `G₂.payoff c a = 1 − G.payoff a c` (FiniteGames l.108–125). So u must be **rational**, and **every row of u must contain a 0 entry** (`counter_zero`). Because G₂ must be in the class, **every column must contain a 1 entry**. There must be some `stageCap` ≥ the row's guarantee and `γ > 0` with every row satisfying `max_b u(a,b) ≥ stageCap + γ`; given minimax this amounts to `max_b u(a,b) > v` for every row a. Symmetrically `min_a u(a,c) < v` for every column c. `counter_best_pos` then follows. **Excluded:** irrational payoffs; any game whose payoffs avoid 0 or 1 (for example payoffs in [0.1, 0.9]); games with a row whose payoffs are all ≤ v, e.g. a dominated or constant row; and games with a column whose payoffs are all ≥ v. For G outside the class there is no G₂, and the statement is vacuous for that G. Matching pennies and rock-paper-scissors with payoffs {0,½,1} are inside. The docstring's "the extra fields are not used by the bound" is a proof claim, not part of the statement. G1 (general) stays OPEN, and G1GEN is running. |

## Weaker than the order's target (parent stays OPEN)
1. **G2**: the b⁻¹ improvement is proved only for the single-player matching-pennies F and D-energy. The order's
   "improves b⁻² to b⁻¹ in G1" (two players, finite games) is not stated. That parent item stays OPEN.
2. **T**: (i) ε = 0 only. The order's moving target has ε-optimality and targets in [ε+κ, 1−ε−κ]. (ii) It is
   conditional on `SamplerAlgebra`, whose `dom` field is the X4/X5 universal-prior dominance. The order's "prove the
   program is in the dominated class, including zero-own-mass histories and coordinate conversion" is therefore
   **assumed via `dom`/`colKernel`, not derived**. That is acceptable for a conditional result but must be listed
   as an external lemma. (iii) h is not certified valid. Report T as "CONDITIONAL, exact-optimality case".
3. **G1-fin**: only the class `RewardableZeroCounterGame` (see table). The order's a.s. g → 0, gap-exceedance counts
   and Paper 4 reuse are still not stated (FGCOR).
4. **F**: "recover the old non-tie count via z = ½ on non-ties" is still not a Lean conjunct (FGCOR).
   The path-measure corollaries close the a.s. part of F, Cor 4.2 and E1+.
5. **E+**: the count is an expectation, not a per-path count. The order allows this ("non-tie count Ω(k/log k)").
6. **S2**: S2A is step 1 only: machine semantics and reflective-oracle existence. Completion, estimability,
   sampling, dominant ζ, policy compilation and Bellman optimality are absent. No Lean object connects `IsReflective`
   to `ThresholdSemantics` or `SamplerAlgebra`. S2 stays OPEN/CONDITIONAL.
7. **S1 naming**: the S1 conclusion is the Prop named `ReflectiveBridge`, but its content is purely semantic. No
   oracle or machine appears. The order says "do not call the resulting family a reflective oracle; check whether
   'reflective bridge' needs splitting". Recommendation: rename it in the paper to "semantic bridge", or split it
   into `SemanticBridge` (S1, proved conditional on KFG) and `LiteralBridge` (S2, open). Never cite
   `semantic_bridge_of_kfg` as "the reflective bridge holds conditional on KFG".

## Conditional premises: are they honest?
- **`KFG`** (both copies): exactly the Fan–Glicksberg theorem and true. It is not stronger and not inconsistent. It is
  the only premise of S1 and S2A, so "conditional on KFG only" is accurate.
- **`SamplerAlgebra`**: no field mentions optimality, ties of π, hitting a target, or `SO`. The fields are:
  semantic closure laws (`mix`, `compl`, `hardcode`, `fixInput`), the one-query reflective law `queryNot_gt` and
  `queryNot_lt`, which is unconstrained at equality and stated for the *completed* `prob` of any Z, and
  `agent_prob`/`agent_halts`, which say π is a same-O a.s.-halting sampler. The order makes that last one a
  premise. The remaining fields are the universal-prior dominance `dom`. The order's rule "a reformulated
  structure containing the desired existential conclusion is a failure" is **not violated**. The hitting conclusion
  needs the separate premise `Optimal S δ` and a proof. The `∃ w` inside `dom` is per-machine dominance, which is
  a WHLT lemma (X4), not the conclusion.
- **`ThresholdSemantics`**: all fields are kernel laws plus dominance. Optimality is separate. TSAMPNV and OLINST
  show both interfaces are inhabited for every π, even non-computable π. The interfaces therefore do not encode
  computability. That is fine because they are premises, but they cannot carry "π is O-computable" claims.
- **`ReflectiveBridge δ`** (as a premise of `conditional_headlines`) is now discharged by S1 modulo KFG. Its content is
  semantic, as noted under S1 naming above.

## Vacuity / conversion risks
- **TSAMP joint vacuity (most important).** TSAMP's hypotheses are `SamplerAlgebra π` **and** `Optimal S δ`.
  TSAMPNV shows only the first. No Lean term gives `∃ π S δ, Optimal S δ`. S1 produces a `ThresholdSemantics`,
  not a `SamplerAlgebra`. Until S2 supplies such a term, TSAMP could be vacuous as far as Lean shows. The ledger's
  "TSAMPNV: the interface is inhabited" must not be read as non-vacuity of T.
- **Duplicate types.** `SamplerAlgebra` exists in two namespaces, and `KFG` exists in two namespaces. The texts are
  identical (diffed), but the types and constants are distinct. A one-line `abbrev` or a shared module would remove
  the gap.
- **`w.toReal`, `log(1/w)`** (G2, PathMeasure, G1-fin): dominance at the root forces 0 < w ≤ 1, as in AUDIT2, so
  there is no `toReal ⊤` leak. E+ uses `ofReal w` with 0 < w < 1.
- **Negative ε** (PathMeasure (b), G2 (ii), G1-fin): `EpsOptimalOnPathGame` with ε < 0 is unsatisfiable, so these
  statements are vacuous there. This is harmless, but do not cite them as "∀ ε ∈ ℝ".
- **`outProb` as a real `⨆`**: it is bounded only when O ∈ [0,1]. Every use sits under that hypothesis
  (`IsReflective`'s own first conjuncts, and S2A conjunct 1).
- **NVA3 / NVA12 degeneracy**: everything is optimal because the predictive is fair. These instances test the
  satisfiability of the hypotheses with binding dominance, not that optimality forces mixing. A δ > 0 non-trivial
  instance is still OPEN.
- **G1-fin**: the statement is vacuous for any G outside the class, because no G₂ exists. The MP column game is
  still not constructed as a named Lean instance (AUDIT2 recommendation, pending under FGCOR).
- **T (b) "⊆" is trivial**, via `fixInput` at arbitrary, possibly invalid, h. Its content is entirely "⊇".
