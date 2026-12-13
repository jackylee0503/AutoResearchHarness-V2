# Q3 paper proofs: T (same-O moving target) and S1 (semantic joint existence)

Status when written (2026-12-13): both PAPER_PROOF drafts, not yet reviewed. Lean status in CONTINUATION_LEDGER.md.
Notation: matching pennies, row reward `u(a,b) = 1[a=b]`, `p(h) = π(1|h)`, `b = 1−δ`, `H` = finite histories
(countable), round index = `|h|`.

---------------------------------------------------------------------------------------------------

## S1 — there is a globally optimal π together with a ThresholdSemantics for that very π

**Theorem S1.** For every `0 ≤ δ < 1` there exist a row strategy `π` and `S : ThresholdSemantics π` (Lean structure
`OracleLayer.ThresholdSemantics`, all fields) such that `π` is globally exactly optimal under `S.ζ`
(`OracleConditional.GloballyOptimal S δ`). Equivalently the Lean Prop `ReflectiveBridge δ` holds.

This is semantic joint existence only. The kernels below are arbitrary measurable families, not outputs of
oracle machines; nothing here is a reflective oracle.

**Consequence for the paper (term split).** `ReflectiveBridge δ` as stated in Lean is implied by S1 and needs no
reflective oracle. The paper must split the term:
- *semantic bridge* `SB(δ)` := `∃ π S, GloballyOptimal S δ` (this is the Lean `ReflectiveBridge`; proved by S1 on
  paper, Lean blocked only on a fixed-point theorem);
- *literal oracle bridge* `LB(δ)` := there is a reflective oracle `O` such that the same-`O` Bayes strategy and the
  completed universal prior, read in column coordinates, form such a pair (target S2).
`conditional_headlines` is therefore conditional on `SB(δ)`, which S1 discharges; the oracle-specific reading of
the headlines still needs `LB(δ)`.

### Proof
Fix positive weights `w : H × ℚ → (0,1)` with `Σ w = 1`.

*Space.* `X = [0,1]^H` (row coordinates `p(h)`) and `Y = [0,1]^{(H×ℚ)×H}` (column-1 probabilities `k_{s,t}(u)`).
`Z = X × Y` is a compact convex subset of the locally convex Hausdorff space `ℝ^{countable}` (product topology,
Tychonoff). Each `y ∈ Y` defines measure kernels `K^y_{s,t}` (column 1 w.p. `k_{s,t}(u)`), the prior
`ζ^y = Σ w_{s,t} K^y_{s,t}` (all components measures, total weight 1).

*Column correspondence* `C(x) ⊆ Y`: `k_{s,t}(u)` is
- `1[(s)_{|u|} column = 1]` if `|u| < |s|` (replay),
- `= 1` if `|u| ≥ |s|` and `p(u) < t`; `= 0` if `|u| ≥ |s|` and `p(u) > t`; any value in `[0,1]` if `p(u) = t`.
Values are nonempty, convex, closed boxes. Graph is closed: each coordinate constraint is the closed set
`{(p,k) : p < t ⇒ k = 1, p > t ⇒ k = 0}` (its complement `{p<t, k<1} ∪ {p>t, k>0}` is open), and products of
closed sets are closed.

*Evidence floor.* For reward-consistent `h` and any `t₀ ∈ ℚ`, `K^y_{h,t₀}` replays `h` so its mass at `h` is `1`.
Hence `Ev_{ζ^y}(h) ≥ w_{h,t₀} =: φ(h) > 0` for every `y`. Reward-inconsistent `h` have evidence `0` for every `y` and
play no role (they are never positive-evidence histories and never reached).

*Continuity of predictions.* For each fixed `h`, `Ev_{ζ^y}(h) = Σ_i w_i m_i^y(h)` and `N^y(h,b) = Σ_i w_i m_i^y(h) K_i^y(b|h)`
where `m_i^y(h)` is a finite product of coordinates of `y`. Each term is continuous in `y` and bounded by `w_i`,
`Σ w_i < ∞`, so both series converge uniformly and are continuous. With the floor `φ(h) > 0`,
`q^y(b|h) = N^y(h,b)/Ev^y(h)` is continuous in `y`.

*Continuity of optimal values.* Let `V^y_D(h)` be the optimal normalized value of the `D`-round truncation
(backward induction: finitely many `max` and finite sums of continuous functions of `q^y(·|h')`, `|h'| < |h|+D`),
continuous in `y`. With rewards in `[0,1]`, `|V^y(h) − V^y_D(h)| ≤ δ^D` uniformly in `y`, so `V^y(h)` (the optimal
value under `ζ^y`) is continuous. The same holds for the forced-first-action value
`Q^y(h,a) = b Σ_c q^y(c|h) u(a,c) + δ Σ_c q^y(c|h) V^y(h a c)`.

*Row correspondence* `R(y) ⊆ X`: `p(h) ∈ [0,1]` with `p(h) = 0` if `Q^y(h,1) < Q^y(h,0)`, `p(h) = 1` if
`Q^y(h,1) > Q^y(h,0)`, free if equal. Nonempty convex closed values; graph closed by continuity of
`y ↦ Q^y(h,1) − Q^y(h,0)` (same open-complement argument).

*Fixed point.* `Φ(x,y) = R(y) × C(x)` has nonempty convex compact values and closed graph on the compact convex `Z`.
By the Kakutani–Fan–Glicksberg theorem there is `(x*,y*) ∈ Φ(x*,y*)`. (Alternative without the infinite-dimensional
theorem: Kakutani on finite truncations `H_{≤D}`, `D → ∞`, plus compactness of `Z`; the closed-graph conditions are
preserved in the limit because every constraint involves finitely many coordinates except `Q`, which is a uniform
limit of finite-depth functions.)

*Optimality.* Let `π*` have `π*(1|h) = x*(h)` and `ζ* = ζ^{y*}`. At every positive-evidence `h`, `π*(·|h)` is supported
on `argmax_a Q*(h,a)`. Standard discounted dynamic programming with bounded rewards (Bellman equation for the optimal
value `V*(h) = max_a Q*(h,a)` and the contraction argument for a greedy policy) gives `V_{π*}(h) = V*(h) ≥ V_ρ(h)` for
every policy `ρ` and every positive-evidence `h`. This is exactly `GloballyOptimal S δ` (Lean uses
`normalizedValue = (1−δ) ⨆_k finiteValue`, which equals the dynamic-programming value; the truncation identity is
already in the library as `ApproxBoundary.Aux_target.trunc_tendsto`).

*ThresholdSemantics fields.* `Index = H × ℚ`, `ζ = ζ*`, `thr s t = K^{y*}_{s,t}`, `wt = w`; `ζ_measure`, `thr_measure`
(coordinates in `[0,1]` define probability kernels), `thr_replay` (replay constraint), `thr_below`/`thr_above`
(threshold constraints at the fixed point, `|u| ≥ |s|`), `wt_pos`, and `dom` (one term of the evidence sum) hold. ∎

### Lean status of S1
Pinned Mathlib (`fc4f59e5`) has no Brouwer, Kakutani or Fan–Glicksberg theorem (searched 2026-12-13).
Plan: prove in Lean `KFG → ∀ δ, ReflectiveBridge δ`, with `KFG` the exact Kakutani–Fan–Glicksberg statement for
`[0,1]^I`, `I` countable, as an explicit premise (an external textbook theorem, not a bespoke assumption).
Status until then: S1 = PAPER_PROOF; S1-Lean = CONDITIONAL-on-KFG target, unconditional Lean BLOCKED on a fixed-point
theorem in Mathlib.

### Points to check in review
1. The continuity proof uses the uniform floor `φ(h)`; without the replay components the predictive could jump where
   evidence vanishes. The floor comes from components `(h,t₀)`, which are part of the Lean semantic interface anyway.
2. Thresholds `t ∉ (0,1)` are allowed by the Lean structure (`t : ℚ`); constraints remain satisfiable.
3. S1 does not say the fixed point is unique or computable, and the kernels need not be computable.

---------------------------------------------------------------------------------------------------

## T — the moving target inside one oracle

Setting (WHLT v1 at the pinned hash, LEDGER_0 §§2–5): `O` a reflective oracle (Def 7 step semantics: a query
`(M, h, q)` is answered `1` if the completed probability `λ̄^O_M(1|h) > q`, `0` if `< q`, randomized if `= q`).
`T_π` a proper same-`O` machine with `λ^O_{T_π}(·|h) = π(·|h)` at EVERY history (D11, incl. zero-own-mass ones).
`T_t` a same-`O` Bernoulli sampler that halts almost surely on every valid history, with fresh private randomness,
`P(T_t(h) = 1) = t(h) ∈ [ε+κ, 1−ε−κ]`.

**Construction.** `Z(h)`: flip a fair coin; heads: run `T_π(h)` and output its bit; tails: run `T_t(h)` and output the
complement. `Z` halts a.s., so `λ̄_Z = λ_Z` (C3) and `P(Z(h)=1) = (p(h) + 1 − t(h))/2`.
Column machine `M_t(h)`: query `O(Z, h, 1/2)` once, output the complement of the answer.
- `p > t` ⇒ `P(Z=1) > 1/2` ⇒ answer `1` ⇒ column `0`;
- `p < t` ⇒ answer `0` ⇒ column `1`;
- `p = t` ⇒ the oracle randomizes; any column law is allowed.
So off ties `M_t` is the Lean `targetOpp π t`. `M_t^s` replays the columns of a valid prefix `s` for `|u| < |s|`
(finite hard-coding, s-m-n), then runs `M_t`. `M_t^s` is proper (one query then output), so it lies in the reflective
class and has prior weight `w_{M_t^s} > 0` (Thm 20 / D16).

**Deriving Theorem 3.3's hypotheses (not assuming them).**
(H-meas) the completed prior's components are measures (C3; single-component ζ as fixed in LEDGER_0 §10);
(H-opt) global exact optimality of the same-`O` Bayes strategy (Thm 18; ε = 0);
(H-valid) `s` valid for `hardcodeOpp s (targetOpp π t)`: replay makes `s` consistent by construction;
(H-dom) on the tie-free region of `s`, `M_t^s` is deterministic and equals `hardcodeOpp s (targetOpp π t)`, so its
mass on every consistent `u` is `1` and `Ev_ζ(u) ≥ w_{M_t^s}` (Thm 20, absolute form, LEDGER_0 §5 correction #10).
Zero-own-mass histories: `T_π` answers there too (D11), so `M_t` is defined and the dominance holds there.
Coordinate conversion: LEDGER_0 C1–C3 (agent/percept ↔ Lean row/column coordinates).
Hence Theorem 3.3 applies: some `h ⊒ s` with `|h| < |s| + N` has `p(h) = t(h)` exactly.
The rational-threshold reduction of Theorem 3.2 (query `(T_π, h, t)`, `t ∈ ℚ`) is a different reduction; Theorem 3.2
is not used here.

**Exact optimality: interior outputs = interior samplable constants.** Let
`S_O = {c ∈ (0,1) : some a.s.-halting same-O sampler outputs 1 w.p. c on every history}`.
Claim: for every valid `s`, `{p(h) : h ⊒ s} ∩ (0,1) = S_O`.
- `⊆`: for `h ⊒ s`, the machine "ignore the input, run `T_π` on the hard-coded `h`" is an a.s.-halting same-O sampler
  with constant probability `p(h)`.
- `⊇`: for `c ∈ S_O`, apply the moving-target result with `t ≡ c`, `κ = min(c, 1−c) > 0`, `ε = 0`, `L` with `δ^L ≤ κ/4`.
Which parameters are what: `c`, `κ`, `L`, `N` are mathematical witnesses only; `T_π`, `T_c`, the hard-coded `h` and
`s` must be supplied as machine code.

**Why a.s. halting matters.** A defective machine whose completion has probability `c` is not enough: the completion
of the fair-coin mixture `Z` is not the mixture of completions when one branch loses mass, so the comparison
`p ≶ t` would be distorted. `S_O` is therefore defined through a.s.-halting samplers.

**External conversion lemmas used** (pinned to WHLT v1): X1 Def 7 step semantics; X2 composition/mixture semantics
of probabilistic O-machines (halting probability of `Z`); X3 Thm 18 global optimality; X4 Thm 20 dominance with
`w_M > 0` for proper machines; X5 C3 `λ̄ = λ` for proper machines; X6 finite hard-coding (s-m-n). No single-path claim.

### Lean status of T
The abstract part is `MovingTarget.moving_target` (PROVED_LEAN). The sampler-level part needs machine semantics that
the Lean library does not have. Planned CONDITIONAL Lean target: an abstract same-O sampler algebra (completion map
`λ̄`, fair-coin mixture, complement, hard-coding, query semantics X1) as explicit premises — closure laws only, never
the conclusion — and the derived A2 hypotheses plus the set equality as theorems.
