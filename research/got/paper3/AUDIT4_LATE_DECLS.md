# AUDIT4: independent statement audit of eight late declarations (lean_proj 57953b6)

Auditor: independent; did not write these declarations. Scope: statements only (proofs are
trusted to the kernel; `checks/verify57.log` shows all eight depend only on
`[propext, Classical.choice, Quot.sound]`, no `sorryAx`).

Scratch check file: `/private/tmp/claude-501/s/561686680862/scratchpad/Audit4.lean`, compiled with
`lake env lean`; no errors. It contains:
- `rfl` checks that the re-copied definitions agree across modules: `SamplerTargetEps.SameO.Valid =
  SamplerTarget.SameO.Valid = SamplerLiteral.SameO.Valid`; `SamplerLiteral.LiteralBridgeMP.{zeta, policyOf,
  IsStepReflective, Cross}` = the `LiteralS2H` copies; `LiteralS2Zeta.LiteralBridgeMP.{zeta, policyOf,
  IsStepReflective, machKernel, wt, enc}` = the `LiteralS2H` copies. All of them pass.
- `OLCondStatementNonneg` is `rfl`-equal to the expected statement, and it implies `OLCondStatement`.
- `1/2 ∈ SO S` for **every** `SamplerTarget.SameO.SamplerAlgebra π` (use `mix agent (compl agent)`), and
  `Valid []`.
- For E1: `equality_w_one_nonvacuity` is destructured and fed directly to
  `Paper3.EqualityBoundary.equality_w_one Unit P ν π w δ ε …`, and part (iii) is derived. The derivation
  typechecks, so the instance matches EQ1Statement's hypothesis list exactly (same constants, same namespaces).
- `DominatesKernelGame … 1 → DominatesKernelGame … w` for `0 < w ≤ 1` (used under item 8 below).

KFG (`Paper3.LiteralS2A.LiteralOracle.KFG`, LiteralS2A.lean:67–73) states the Kakutani–Fan–Glicksberg
theorem. The hypotheses are a Hausdorff locally convex real TVS, compact convex nonempty `K`, `F` with
nonempty convex values in `K` on `K`, and a closed graph over `K`. The conclusion is that a fixed point
exists. This is the standard, true theorem, so it is a satisfiable premise and not a contradictory one.
Decls 1, 2, 5 and 6 all use this same constant (through `open Paper3.LiteralS2A.LiteralOracle`, and
it is passed unchanged to `LiteralBridgeFinal`).

---

## 1. `Paper3.LiteralEndToEnd.sampler_literal_teps` (LiteralEndToEndT.lean:65–95)

**(a) Statement.** Assume KFG. For every rational δ with 0 ≤ δ < 1 there EXIST O, cr, A and a
`SamplerTargetEps` sampler algebra S for π_A = policyOf O A such that:
- O is step reflective;
- cr T y is the crossing point of every (T, y);
- π_A is globally exactly optimal under S.ζ (`Optimal`, ε = 0);
- Ev_{S.ζ} = Ev_{zeta cr} at every history;
- FOR ALL ε ≥ 0, every T with S.Halts T, every κ > 0 with ε+κ ≤ prob T h ≤ 1−ε−κ at every h, every
  L > 0 with δ^L ≤ κ/4, and every Valid s, there exist w > 0 and h ⊒ s with
  |h| < |s| + detcapDepth 2 w 1 (1−ε−κ) ε L, such that h has mass 1 under the hard-coded target
  opponent and π_A(1|h) = prob T h.

**(b) Comparison with Thm T (tex l.992–1001).** It matches. Three caveats:
- S is existential and abstract. `S.Mach`, `S.prob` and `S.Halts` are not stated to be O-machine
  codes or λ̄^O. The only link to the literal model is `agent_prob` (π_A) together with evidence
  equality to ζ^O. "Same-oracle" is therefore the name of the interface, not a proved property of S.
  The paper's wording "a same-oracle sampler algebra S" is accurate only in the interface sense, and
  one sentence saying so would help.
- The depth bound depends on an existential w, so it is not explicit.
- Because π_A is exactly optimal, the "every ε ≥ 0" clause only narrows the admissible T. Its
  content beyond ε = 0 is the changed depth parameter.

**(c) Vacuity.** The hypotheses are satisfiable: T = mix agent (compl agent) has prob ≡ 1/2 (checked
for every algebra), s = [] is Valid, and κ ≤ 1/2−ε with ε < 1/2 works. The `transport` of l.21–56 is
field-by-field projection, so it cannot change the meaning.

**Verdict: OK-with-caveat** (the abstract S is not pinned to O-machines).

## 2. `Paper3.LiteralEndToEnd.literal_headlines` (LiteralEndToEndHeadlines.lean:56–86)

**(a) Statement.** Assume KFG. For rational 0 < δ < 1 there EXIST O, cr, A, M satisfying all of:
- O is reflective and step reflective;
- cr is the crossing function;
- A halts a.s. on every enc h;
- the completed kernels K_{M s t} satisfy the replay law, the below-threshold law and the
  above-threshold law;
- π_A is globally 0-optimal under zeta cr;
- (a) for all s, t with hm_{K_{M s t}}(s) = 1 and t ∈ (0,1) ∩ ℚ, some h ⊒ s has π_A(1|h) = t;
- (b) for all k, S_k against K_{M [] 1/2} is at most log(1/wt) · (b² + b⁻²)/(b/2)².

**(b) Comparison with Thm lit (II) (tex l.864–886).** It matches, including w = 2^{-(code+1)}
(the definition of `wt`). Remark rem:litlimits(5) is correct: the laws are on completed kernels,
and halting of M is not stated.

**(c) Vacuity.** s = [] satisfies the premise of (a). wt > 0, so the bound in (b) is finite. The
`litSemantics` fields (l.21–45) are built from the same O, cr, A, M that appear in the conclusion,
so the (a)/(b) conjuncts are about the exhibited objects.

**Verdict: OK.** It is now superseded by decl 5, see the paper note there.

## 3. `Paper3.LiteralS2Zeta.single_component_zeta` (LiteralS2Zeta.lean:1997; statement l.87–101)

**(a) Statement.** For all rational 0 ≤ δ < 1, ALL step-reflective O, and ALL cr with Cross, there
EXIST codes Q and A with:
- (i) Q halts a.s. on enc h whenever Ev_{zeta cr}(h) > 0;
- (ii) Ev_{zeta1 cr Q} = Ev_{zeta cr} everywhere;
- (iii) wt T · hm_{K_T}(h) ≤ Ev_{zeta1}(h) for all T and h;
- (iv) A halts a.s. everywhere, and π_A is globally 0-optimal under zeta1 cr Q.

**Locked statement.** `S2ZetaStatement` and its header definitions are textually identical to
`problems_wave3/S2ZETA/Target.lean`. A `diff` shows only the added `namespace Paper3.LiteralS2Zeta`.
The local copies are `rfl`-equal to the LiteralS2H copies (scratch check).

**(b) Comparison with Thm zeta (tex l.890–905).** It matches. The paper omits cr, which is harmless:
step reflectivity yields a crossing point for every (T, x), and crossing points are unique (two
crossings c1 < c2 give a rational p between them with O = 0 and O = 1). Hence cr exists and is
unique, and the ∀cr is not vacuous. The paper's three "not in Lean" caveats are accurate.

**(c) Vacuity.** The ∀O premise is satisfiable only through KFG (S2B), as the paper says. (iii) is
easy once (ii) holds; the substantive part is (ii).

**Verdict: OK.**

## 4. `GrainOfTruth.Games.OracleConditional.oracle_conditional_nonneg` (LiteralHeadlinesNonneg.lean:14–26)

**(a) Statement.** This is `OLCondStatement` (OracleConditional.lean:38–47) with `0 < δ` replaced by
`0 ≤ δ`. It is otherwise identical, which the scratch `rfl` check confirms. It quantifies over all
π, every ThresholdSemantics S, every real δ ∈ [0,1), and every `GloballyOptimal S δ`, and concludes
headlines (a) and (b).

**(b) Intended claim.** The oracle-conditional headlines also hold at δ = 0. It matches and strictly
generalizes Thm olcond; the scratch check derives the old statement from it.

**(c) Vacuity.** At δ = 0 the bound in (b) is log(1/w) · 2/(1/4) = 8 log(1/w), which is finite and
not trivial. The premises are inhabited by `semantic_interface_consistent`, provided optimality
holds. As in the original, joint satisfiability with optimality comes from the literal instance
(decl 5).

**Verdict: OK.**

## 5. `Paper3.LiteralEndToEnd.literal_headlines_nonneg` (LiteralHeadlinesNonneg.lean:81–111)

**(a) Statement.** Identical to decl 2, except that `0 ≤ δ` replaces `0 < δ` (l.82).

**(b) Intended claim.** The literal headlines also hold at δ = 0. It matches.

**(c) Vacuity.** Same as decl 2.

**Paper follow-up.** rem:litlimits(9) ("part (II) does not [cover δ = 0]", tex l.976) and Thm lit
(II) "If 0 < δ < 1" (l.875) are now outdated. Thm olcond "Let 0 < δ < 1" (l.721) can also be
widened.

**Verdict: OK.**

## 6. `Paper3.LiteralEndToEnd.sampler_literal_tsamp` (LiteralEndToEndTSamp.lean:63–91)

**(a) Statement.** Assume KFG. For rational 0 ≤ δ < 1 there EXIST O, cr, A and a `SamplerTarget`
algebra S for π_A with:
- O step reflective, cr crossing, π_A Optimal under S.ζ, Ev_{S.ζ} = Ev_{zeta cr};
- (a) the ε = 0 exact hit (κ ≤ prob T ≤ 1−κ ⇒ ∃ w > 0, h ⊒ s with a depth bound and π_A(1|h) = prob T h);
- (b) for every Valid s, {π_A(1|h) : h ⊒ s} ∩ (0,1) = SO S.

**(b) Intended claim.** The ε = 0 set equality of Thm TSAMP holds for the literal agent. It matches.
Notes:
- The hit in (a) omits the "consistent with the hard-coded target opponent" conjunct, because that is
  how `TSampStatement` (SamplerTarget.lean:97–107) is stated. Decl 1 supplies it.
- The tex sentence at l.1002–1004 ("this transport is on paper only \stP") is now outdated.

**(c) Vacuity.**
- Both sides of the set equality are nonempty: 1/2 ∈ SO S for every algebra (scratch check).
  Therefore 1/2 ∈ LHS by the equality, so it is not ∅ = ∅.
- `Valid []` holds.
- Caveat (as in decl 1): S is existential and abstract, so SO S is "constants samplable by
  a.s.-halting machines **of S**", not provably by O-machine codes. The equality is real, but "S_O"
  in the paper should be read as SO of the exhibited interface.

**Verdict: OK-with-caveat** (the abstract S is not pinned to O-machines).

## 7. `Paper3.EqualityBoundaryNV.equality_w_one_nonvacuity` (EqualityBoundaryNV.lean:79–98)

**(a) Statement.** There EXIST P (a prior over `Unit`), ν, π, w, δ and ε satisfying the following,
which are exactly the seven hypotheses of EQ1Statement (EqualityBoundary.lean:20–27) in order, plus
ε = (1−δ)/2 and w = 1:
- `IsMeasureKernel ν`;
- every component of P is a measure kernel;
- `DominatesKernelGame matchingPenniesGame P ν w`;
- `ThresholdHalf π ν`;
- 0 ≤ δ < 1;
- `EpsOptimalOnPathGame matchingPenniesGame P δ ε π`.

The witness is the point prior on the fair coin, ν = the fair coin, π = `uniform`, δ = 1/2, ε = 1/4,
w = 1.

**(b)/(d) Intended claim.** The hypotheses of E1 / Thm 5.2 are jointly satisfiable with ε = b/2 and
w = 1. It matches. The constants are the same ones (`GrainOfTruth.Games.ZeroSumGen.*`,
`GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf`, `IsMeasureKernel`), and the scratch file applies
`Paper3.EqualityBoundary.equality_w_one Unit P ν π w δ ε` to the instance and derives (iii) by
`.2.2 h8 h9`.

**(c) Vacuity and degeneracy.**
- The instance is degenerate, as the docstring and tex l.576–579 say: π ≡ 1/2, so the conclusion of
  (iii) holds trivially. ThresholdHalf against the fair coin in fact forces π(1|h) = 1/2 everywhere,
  so no non-trivial π fits this P and ν.
- Only one δ is exhibited.
- This is exactly what the paper describes "on paper". The tex sentence at l.576 ("There is no Lean
  non-vacuity instance for Theorem E1") is now outdated.

**Verdict: OK** (degenerate by design; it shows only satisfiability of the hypotheses).

## 8. `Paper3.ForcedEndpointMono.forced_endpoint_mono` (ForcedEndpointMono.lean:20–43)

**(a) Statement.** For all real δ, w, ε with 0 ≤ δ < 1, 0 < w < 1 and ε ≥ (1−δ)/2, there EXIST π,
μ, ν satisfying:
- μ and ν are measure kernels, and μ has full support;
- ThresholdHalf π ν;
- the point prior on μ dominates ν with ofReal w;
- π is globally ε-optimal;
- for every N there is a depth n ≥ N where every history is a non-tie;
- there is a strictly increasing e with S_{e j+1} = j+1.

**(b) Intended claim.** Table 1 (tex l.656–661), cell ε > b/2, 0 < w < 1 (and ε = b/2). It matches
"∃ for every w: sup S_k = ∞".

Caveat: compared with `EQ2Statement` (ForcedEndpoint.lean:19–40), two conjuncts are discarded
(l.40 `_`s):
- full support of π;
- "best dominance constant < 1" (∃h with hm_ν(h) = 1 and Ev(h) < 1).

`DominatesKernelGame … w` alone does not place the witness in the "w < 1" column, since dominance at
constant 1 implies dominance at every w ≤ 1 (scratch check). Without that conjunct, the cell's
separation from the w = 1 column rests on the full-support-μ conjunct and on the reader. This is not
a falsehood, because the column label means "the dominance constant is w" and the witness is the E2
one, which does have best constant < 1 by forced_endpoint. Still, the two conjuncts cost nothing to
keep and should be restored.

The Table 1 cell's "\stP, monotonicity in ε" can now cite this declaration.

**(c) Vacuity.** No premise is contradictory: for every admissible (δ, w, ε) the premise set is
nonempty.

**Verdict: OK-with-caveat** (dropped conjuncts: best constant < 1 and π full support).

---

## Summary

| # | Declaration | Verdict |
|---|---|---|
| 1 | sampler_literal_teps | OK-with-caveat (abstract S, not pinned to O-machines; existential w in the depth bound) |
| 2 | literal_headlines | OK |
| 3 | single_component_zeta | OK (verbatim match with the locked Target.lean) |
| 4 | oracle_conditional_nonneg | OK |
| 5 | literal_headlines_nonneg | OK |
| 6 | sampler_literal_tsamp | OK-with-caveat (same abstract-S caveat; set equality nonempty) |
| 7 | equality_w_one_nonvacuity | OK (degenerate π ≡ 1/2 by design; applies to equality_w_one verbatim) |
| 8 | forced_endpoint_mono | OK-with-caveat (drops "best constant < 1" and π full support) |

None is MISSTATED or VACUOUS.

Paper sentences now outdated:
- tex l.576, "no Lean non-vacuity instance for E1";
- l.875 / l.976, δ = 0 not covered by (II);
- l.721, olcond 0 < δ;
- l.1002–1004, TSAMP transport "on paper only";
- Table 1 l.660, \stP monotonicity.
