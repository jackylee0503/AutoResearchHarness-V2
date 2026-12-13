# Red-team review — Paper 3 continuation (independent, 2026-12-13)

Reviewer: independent agent, no part in the proofs. Scope: statement-level audit of the claim ledger
(HANDOFF §1–§6, CONTINUATION_LEDGER, B0/B_BRANCH, S2_PLAN) against CONTINUATION_ORDER.md and the Lean
sources at experiment-workspace `e3b4a56`, plus spot-checks of proofs where a statement looked suspicious.
Lean checks were compiled only in `~/dev/lean_clones/scratch_lean_proj` (sources byte-identical to the main
`lean_proj`: all 83 `Games/*.lean` and `VerifyPaper3.lean` compared with `cmp`); the scratch files were deleted
afterwards.

## Summary verdict

**No Lean theorem was found to be false, vacuous by a false premise, or dependent on a non-standard axiom.**
`KFG` is a correct statement of Kakutani–Fan–Glicksberg. The composition in `LiteralBridgeFinal` is genuine.
I built all 52 imports of `VerifyPaper3.lean` in the scratch clone (`lake build`, exit 0) and ran it: 56
`#print axioms`, every one `[propext, Classical.choice, Quot.sound]`, no `sorryAx`. (This is a separate working copy,
not a fresh `git clone`.)

The problems are in **what the theorems are said to establish**:

1. The S2 "literal bridge" is a theorem about a self-built model (binary matching pennies, mixture-of-completions
   prior, rational δ, non-effective oracle). It is not the S2 the order asked for (single-component WHLT
   `ζ = λ̄_Q`, estimability, App D), and it is not "WHLT Thm 18 literal". The HANDOFF status line under-discloses this,
   and the frozen B0 contract uses the other `ζ`.
2. The paper's flagship end-to-end statements — "the literal oracle agent is forced to mix / tie" and "T holds for
   the literal sampler algebra" — are **not Lean declarations**. The pieces live on unlinked copies of definitions
   (one of them a different *type*). I checked that both gaps close with ~40 lines each, so this is packaging, but
   as shipped the AUDIT3 "T may be vacuous in Lean" caveat is formally still open.
3. The B1 "candidate route" in HANDOFF §6 / B_BRANCH §B-c.1″ is refuted by the project's own theorems.

Counts: **3 MAJOR** (all "weaker than / different from what is claimed", none invalidates a Lean proof),
**14 MINOR**, **11 prose over-claims**.

---

## MAJOR findings

### MAJOR-1. S2 as delivered is a variant of the ordered target; the status line and "= WHLT Thm 18 literal" mis-describe it

Declarations: `Paper3.LiteralS2H.LitBridge` (LiteralS2H.lean:80), `LiteralBridgeMP.zeta` (LiteralS2H.lean:62,
LiteralS2F.lean:62), `Paper3.LiteralS2F.S2FStatement` (LiteralS2F.lean:79), HANDOFF.md:26 ("S2 literal bridge |
PROVED_LEAN modulo KFG | … `LiteralS2F.optimal_agent` = WHLT Thm 18 literal … | KFG only; rational δ").

What the Lean theorem actually says: under KFG, for rational `0 ≤ δ < 1`, there are a step-reflective `O` on the
`Nat.Partrec.Code` decision-tree model, an a.s.-halting agent code `A`, threshold codes `M s t`, such that `π_A` is
globally exactly optimal for the **Bayes mixture `Σ_T 2^{-(encode T+1)} · λ̄^O_T`** (prior indexed by all codes, each
component a completed kernel).

Differences from the order's S2 ("Follow WHLT v1 §§6–8 and Apps C–D … Use the single-component prior with kernel ζ
in the column coordinates … completion, estimability, sampling, dominant ζ … in separate declarations"):

- **Different prior, hence a different agent.** WHLT's `ζ` is `λ̄^O_Q`, the completion of one universal machine; the
  preprint §6 itself states "the bridge must therefore use the single-component prior whose only kernel is ζ" because
  completion does not commute with mixing (footnote 9). The Lean agent is optimal for the mixture of completions,
  which is a legitimate dominant measure but is not WHLT's `ζ`, and `π_A` is not WHLT's Thm 18 policy. HANDOFF §4
  mentions the switch ("sidesteps the footnote-9 ratio issue"), but HANDOFF §1 lists the premises as "KFG only;
  rational δ" and calls S2F "WHLT Thm 18 literal". Concrete consequence: no statement about *WHLT's* agent
  (their `ζ`, general alphabets/games) is obtained; for that agent the §6 headlines still rest on the citations
  (Thm 18, 20).
- **B0 is frozen on the other `ζ`.** B0_CONTRACT §1 (v1.0, "frozen") fixes `ζ^O := λ̄^O_Q (WHLT Alg 1)` and "template
  `A_i` = WHLT Thm 18 machine". The only literal template that exists in Lean (S2F's `A`) is for the mixture prior.
  Any B result that leans on S2F is under a different contract; by B0's own rule this needs a version bump.
- **Not delivered and not listed as missing:** estimability (dropped: S2_PLAN "not needed for S2F's route"); App D
  limit-computability of `O` (the `O` in `LitBridge` is a bare KFG fixed point — HANDOFF flags this for B-a only);
  any finite alphabet beyond binary; any game beyond matching pennies; computable real δ (order: "identify exactly
  which computable δ and effective tails the machine result uses" — answer given is "rational", not stated as a
  limitation of scope in the S2 row).
- **"Oracle-computable universal prior" is only partly in the statement.** `LitBridge` says each *component* is a
  machine completion. That the mixture's (action-conditional) posterior predictive is itself the output law of an
  O-machine is not asserted anywhere for the matching-pennies `zeta`; `LiteralS2E.mixture_sampler` proves a
  *sequence-prediction* analogue on a different copy of the model (see MAJOR-2).

Why MAJOR: the order says "Never weaken the target silently" and "A weaker theorem leaves its parent OPEN". The
honest row is: *S2 PROVED_LEAN modulo KFG for the mixture-of-completions variant (binary MP, rational δ, oracle not
shown limit-computable); S2 as ordered (single-component `λ̄_Q`, estimability, App D) OPEN.* The Lean theorem itself
is sound and is a real result.

### MAJOR-2. The end-to-end claims are not Lean declarations; the pieces sit on unlinked copies (one is a different type)

(a) **T.** `Paper3.SamplerTargetEps.sampler_moving_target_eps` quantifies over
`Paper3.SamplerTargetEps.SameO.SamplerAlgebra` (SamplerTargetEps.lean:29). `LiteralBridgeFinal.sampler_literal`
produces a `Paper3.SamplerLiteral.SameO.SamplerAlgebra` (SamplerLiteral.lean:30). The two structures are textually
identical (diffed, also identical to the copies in `SamplerTarget` and `SamplerInterface`) but they are **four
distinct structure types**; Lean rejects the coercion (checked: `example (S : SL π) : SE π := S` → "Type mismatch").
So no declaration in the repo instantiates TEPS/TSAMP at an algebra with `Optimal`. AUDIT3's caveat 1 ("T may be
vacuous in Lean") is therefore **formally not closed**, contrary to HANDOFF.md:24 and ledger "T CLOSED modulo KFG".
Mitigation (verified): a field-by-field transport `tr : SL π → SE π` (33 fields, all by projection) typechecks, and
with it I proved in the scratch clone, standard axioms only,
`KFG → ∀ δ:ℚ ∈ [0,1), ∃ O A (S : SE (policyOf O A)), ∀ T κ L s, [TEPS hypotheses at ε = 0] → ∃ h, s <+: h ∧ π_A(1|h) = S.prob T h`.
So the claim is true; it just is not in the library.

(b) **Literal headlines.** `literal_bridge : KFG → … → LitBridge δ ∧ ReflectiveBridge δ`. The second conjunct is an
independent existential (`∃ π S, GloballyOptimal S δ`): the statement does not say its `π` is `policyOf O A`, and
for rational δ it already follows from `semantic_bridge_of_kfg`. Chaining it into `conditional_headlines` yields
`∃ π S, (a) ∧ (b)`, and that conclusion is satisfiable with **no oracle and no optimality** (take `thr [] ½` to play
column 0 at ties, `π = ½` on all-column-0 histories and `π(1|h) = q_{|h|}` elsewhere with `q` enumerating
`ℚ∩(0,1)` infinitely often; R2 already flagged the existential form as "MAJOR (prose)" and it was never fixed).
Hence **no Lean declaration states "the literal agent `π_A` hits every rational level / has a bounded expected
non-tie count against the literal threshold machine"** — the paper's actual headline. Mitigation (verified): from the
fields of `LitBridge` alone one can rebuild `ThresholdSemantics (policyOf O A)` and apply `oracle_conditional`; I
proved in scratch, for `0 < δ`,
`LitBridge δ → ∃ O cr A M, IsStepReflective O ∧ (∀ s t, valid → 0<t<1 → ∃ h ⊒ s, π_A(1|h) = t) ∧ (∀ k, S_k ≤ log(1/wt(M [] ½))·(b²+b⁻²)/(b/2)²)`.
So `LitBridge` is strong enough; the theorem should be added and `ReflectiveBridge` dropped from the headline.

(c) **The "S2A → S2B → S2C → S2E → S2F" chain of HANDOFF §2 is not a Lean dependency chain.** `LiteralS2F`,
`LiteralS2H`, `SamplerLiteral` import only `LiteralS2A` and re-prove step-oracle existence, crossing uniqueness, C3
and the samplers privately. `LiteralS2B`, `LiteralS2C`, `LiteralS2E`, `OracleNonUnique`, `OracleLocalMod` each
re-declare the whole machine model with their own `inductive Node`; consequently their `outProb`, `IsReflective`,
`IsStepReflective` are **not definitionally equal** to the S2A ones (checked: `rfl` fails for `Node` and `outProb`
between S2A and S2B, and for `IsStepReflective` between BA and S2B; only the seven `KFG` copies are defeq). So
S2B/S2C/S2E/BA/BL are theorems about five separate isomorphic models that the final bridge never uses, and e.g.
B-a's two oracles cannot be fed to S2F's agent without a bridge lemma. Mitigation (verified): `outProb` of S2A and
S2B are propositionally equal by a 30-line induction on `hp`, so this is again packaging — but HANDOFF.md:26
("from LiteralS2A/B/C/E") and §2 describe a dependency that does not exist, and AUDIT3 caveat 5 ("consolidate at
packaging") was not done.

Why MAJOR: "PROVED_LEAN" in this project means a gate-checked declaration; for the two statements a reader will
look for first, there is none, and one of the audit caveats reported closed is open at the type level. Fix cost is
small (Appendix).

### MAJOR-3. HANDOFF §6 / B_BRANCH §B-c.1″: the candidate route for B0-L5 is ruled out by the project's own theorems

Text: "Candidate route: generic choice of `O` (no small-index rational crossings) + quantitative 2⁻ⁿ influence bound +
a continuation/selection theorem".

The obstruction paragraph is right that an interior tie must be preserved exactly: if `c^O(T,x) = p ∈ ℚ` and
`O(T,x,p) ∈ (0,1)`, then `O_n → O` pointwise forces `O_n(T,x,p) ∈ (0,1)` for large `n`, hence `c^{O_n}(T,x) = p`
exactly. (It over-states the case `O(T,x,p) ∈ {0,1}`, where a one-sided move of the crossing is allowed.)

But the genericity step is impossible. S2F's agent (LiteralS2F.lean:410 `agent_code`) is "one query `(D, x, ½)`,
output the answer", with `D` a fixed code depending only on δ — exactly the B0 template ("π(α|h)=1 iff
O(T_αβ,h,½)→1; the oracle randomizes at the tie"). So `π_A(1|h) = O(D, enc h, ½)`. `optimal_agent` holds for
**every** step RO, and (b) of MAJOR-2 then gives (for `0 < δ`; B0 fixes δ = ½), for every step RO `O`, every valid `s` and every rational
`t ∈ (0,1)`, some `h ⊒ s` (within the explicit depth of Thm 3.2) with `O(D, enc h, ½) = t ∈ (0,1)`. Step-reflectivity
forces `c^O(D, enc h) = ½` there. Therefore:

- every step RO has rational crossings (at `½`, the smallest-index rational) with interior answers at template
  coordinates `(D, enc h, ½)` of bounded depth, in every subtree — "an `O` whose small-index crossings are not at
  small-index rationals" does not exist once the index bound passes that depth, and B0-L5 needs every index;
- any `O_n → O` must keep `c^{O_n}(D, enc h) = ½` exactly at each such `h` from some `n` on, i.e. the template must
  stay exactly indifferent under `ζ^{O_n}` at infinitely many prescribed histories. (Also, by public statements
  alone, `c^O(A, enc h) = t` for every rational `t`.)

So forced mixing is itself the rigidity that blocks the "generic" route; the realistic alternatives are (i) a
perturbation supported on coordinates that provably do not move any `Q₁(h) − Q₀(h)` at tie histories, or (ii)
turning this into an isolation/rigidity statement. B1 is already reported OPEN, so no theorem is affected, but the
"next obstruction" hand-off sends the next worker down a dead end and misses the strongest available structural
fact. (This uses the Lean model's template; note MAJOR-1 on B0's `ζ`.)

---

## MINOR findings

1. **`LitBridge` does not assert that the threshold machines halt.** The laws for `M s t` are stated on
   `machKernel cr (M s t)` (the completion), not on `outProb`. For a non-halting code the completion is a free
   coordinate, so as a statement `LitBridge` does not say `M s t` *behaves* as a threshold opponent. The proof's
   `M` does halt surely (`query_completion`); add `∀ s t u, outProb O (M s t) (enc u) true + … false = 1`.
2. **`TLitStatement` pins only `π = policyOf O A` and the evidence of `S.ζ`.** `Mach := Code`, `prob := cr`,
   `Halts := a.s. halting on encoded histories` are true of the witness (SamplerLiteral.lean:1218–1262) but are not
   in the Prop; "the instance is the LITERAL one" is a proof-level fact.
3. **The depth bound in TEPS/TSAMP is contentless.** `∃ w > 0, ∃ h, … h.length < s.length + detcapDepth 2 w 1 c ε L`
   (SamplerTargetEps.lean:104, SamplerTarget.lean:103): `detcapDepth → ∞` as `w → 0`, and `w` is existential and
   unconstrained, so the clause is equivalent to `∃ h`. `oracle_conditional` (a) drops the depth altogether (R2). No
   Lean statement carries an explicit depth for the oracle/sampler level; in the literal instance it would be
   `w = 2^{-(encode M + 1)}` for a code `M` obtained by `choose` from `Code.exists_code`, i.e. not explicit.
4. **TEPS requires the target bounds at every history** (`∀ h, ε+κ ≤ prob T h ≤ 1−ε−κ`), the order says on valid
   histories; and the literal instance exists only for the exactly optimal S2F agent. "For every step RO, every
   proper ε-optimal agent code, every proper target code" is not stated at machine level (the private
   `exists_sampler` is generic in `A` but exact-optimality only).
5. **No coordinate conversion at the literal level.** Opponent machines read row-coordinate histories (`enc`:
   row bit, then column bit). The order's "prove the program is in the dominated class, including … coordinate
   conversion" is satisfied by modelling choice, not by a lemma. Related: there is no literal *two-agent* instance
   (column-role optimal agent + cross-dominance), so G1/B-b are not Lean-backed for reflective-oracle players; B0-L4
   is still an unproved obligation.
6. **NVA12D does not close the AUDIT2 degeneracy caveat.** The witness (ForcedMixingNVDiscount.lean:94–131) is the
   same prior `½K₀ + ½K₁` with fair predictive at every positive-evidence history (`predict_half`), so every policy
   is optimal at every δ; `π` = pure 0 then uniform hits `t = ½` by construction. Setting δ = ½ only exercises
   `δ^L ≤ …`. A δ > 0 instance of Thm 3.2/3.3 where optimality actually constrains `π` is still missing in Lean
   (only NVA3F, for Thm 4.1, has a forced element). The docstring's "genuine" and HANDOFF §4/§8 "done" over-state.
7. **G1 for finite games: rational payoffs; a.s. and counts incomplete.** `PGame.payoff : … → ℚ`; the order says
   payoffs in [0,1]. `g_t → 0` a.s. is proved for matching pennies only (FGCOR (d)); exceedance counts for MP and the
   narrow `RewardableZeroCounterGame` class only (FGCOR (b),(c), with the old b⁻² constant), not for `PGame`.
   HANDOFF.md:23 lists "G1 a.s." without the MP restriction. `PGame` exists as two distinct structures
   (MutualGeneral vs MutualGeneralBinv).
8. **Improved Thm 4.1 constant is not a declaration.** HANDOFF §4 "Thm 4.1's (1−δ)⁻² improves to (1−δ)⁻¹ via G2" is
   correct mathematics (`S_k·(b/2−ε)² ≤ (b²+b⁻¹) ln(1/w)` from `stopping_energy` (ii) and FGCOR (a)) but is a paper
   corollary of two Lean statements. Same for "F recovers the old non-tie count" (FGCOR (a) is the pointwise fact
   only; HANDOFF.md:18 says "counts").
9. **B_BRANCH B-a step 4 is a non sequitur.** "Hence the mixtures `ζ^{O⁰}` and `ζ^{O¹}` differ at every history
   (the `M`-component's contribution differs)": one component differing does not imply the mixture differs, since
   the two oracles are different fixed points and every other component may change too. The Lean `BAStatement`
   correctly claims only that `M`'s law differs; "the templates produce different predictive measures" is unproved.
10. **`BAStatement` does not state that `T*` is non-halting/free** (docstring only), and BA/BL live on their own
    copies of the model (MAJOR-2c). Harmless for "two distinct step ROs".
11. **Order items not delivered and not listed as open in HANDOFF:** the single truth table for E1/E2/Thm 4.1/Thm 5.1
    and the abstract's strict/weak inequalities; "show how to reuse [G1] in the Paper 4 upper bound"; the L² triangle
    bound `(b+b^{-1/2})²` (it would improve `b²+b⁻¹`); "search for sharp joint dependence on patience" (G3);
    "show that the cross-coverage assumptions hold on some distinct-oracle instances" (B); extension of
    PRIOR_WORK_AUDIT.md to the new claims (file last modified 12:49, before any continuation result — F/G1/G2 vs
    quantitative merging literature is unaudited).
12. **E1 (w = 1) still has no Lean non-vacuity instance** (AUDIT2 note; trivial on paper).
13. **`literal_bridge` at δ = 0** gives `ReflectiveBridge 0`, but `oracle_conditional` needs `0 < δ`; no headline at
    δ = 0.
14. **Weights are `2^{-(encode T+1)}` over Mathlib's `Encodable Code`,** not prefix-free description lengths as in
    B0 §1. Immaterial mathematically; record it.

## Over-claims in HANDOFF / ledger prose

1. HANDOFF.md:26 — "from LiteralS2A/B/C/E"; "`optimal_agent` = WHLT Thm 18 literal"; premises "KFG only; rational δ"
   (MAJOR-1, MAJOR-2c).
2. HANDOFF.md:24 and ledger "T CLOSED modulo KFG" — true mathematically, no declaration (MAJOR-2a).
3. HANDOFF §2 diagram — "S2H ⇒ literal_bridge: LitBridge(δ) ∧ ReflectiveBridge(δ)" then "ReflectiveBridge(δ) ─► OLCOND
   (§6 headlines (a),(b) for that π)": the existential loses "that π"; the literal reading is not declared (MAJOR-2b).
4. HANDOFF.md:27 "R1 clean replay | PASS" vs §5 "Clean-clone replay: [result pending — fresh `git clone` at e3b4a56]".
   R1 passed at 5e743d4 (baseline); the 56-declaration clean clone is pending by the document's own text.
5. Evidence files cited but not found anywhere under `~/AutoResearchHarness-V2` or `~/dev`: `verify56.log`
   (HANDOFF §5), `checks/R_clean_build.log` (ledger R1). `checks/` contains only `check_e2_endpoint.py`.
6. HANDOFF §5 "Every result passed the harness gate (… deterministic replay `matches_final_state: true`)" vs ledger:
   several results passed by manual `verify-root` after the NV files were edited and re-locked with `--replace`, and
   batches 51–53 were "resumed without preflight" with a differing `harness_sha`. State this as it happened.
7. HANDOFF §4 (§8 bullet) "NV … done (NVA12, NVA12D with δ>0 …)" — literal clauses hold; the degeneracy AUDIT2 asked
   to remove is still there for Thm 3.2/3.3 (MINOR-6).
8. HANDOFF §4 (§6 bullet) "(iii) … exact Bayes conditionals sampled by rejection (S2E)" — S2E is a
   sequence-prediction sampler on a separate model copy; the matching-pennies sampler is private to S2F.
9. HANDOFF.md:20 "G1 finite constant-sum games | PROVED_LEAN" — add "rational payoffs; energy bound only".
10. HANDOFF §4 does not carry R2's 15 prose corrections (abstract "All results are formalized", "unboundedly many
    non-tie rounds" = expected count, etc.) and has no entry for the abstract; the order asked for corrections to
    §§1, 4–9 and the abstract's inequalities.
11. HANDOFF §6 — candidate route (MAJOR-3).

## Things checked and found OK

- **KFG** (all seven copies, mutually defeq): Hausdorff (`T2Space`) locally convex real TVS, `K` compact convex
  nonempty, `F` with nonempty convex values inside `K` on `K`, graph `{p | p.1 ∈ K ∧ p.2 ∈ F p.1}` closed in `E × E`
  (⇒ closed values, u.h.c. since `K` is compact), conclusion `∃ x ∈ K, x ∈ F x`. This is Fan–Glicksberg; restricting
  to `E : Type` only weakens the premise; no instance clash; every application is at a `Type`-0 function space.
  Pinned Mathlib has no Kakutani/Fan–Glicksberg fixed-point theorem (grep), so "absent from Mathlib" is accurate.
- **Machine semantics** (`nodeAt`, `hp`, `outProb`): decision-tree form of probabilistic oracle machines over
  `Nat.Partrec.Code`; queries may name any code including the caller; independent answers per call; `outProb` is a
  bounded monotone sup when `O ∈ [0,1]` (always under hypothesis). `IsReflective` = FTC; `IsStepReflective` = D3 form;
  `Cross` is unique whenever it holds, so `cr` is pinned and lies in `[λ(1), 1−λ(0)] ⊂ [0,1]`: `clip` in `machKernel`
  is a no-op and hides nothing.
- **`enc` dropping rewards** is harmless (reward-inconsistent histories have mass 0; laws are stated for all `u`).
  **Positive-evidence optimality** is all reward-consistent histories (the coin machine is a component).
- **Composition** (`s2f_for_s2h`, `s2f_for_tlit`): `LiteralBridgeMP` blocks and `S2FStatement` in `LiteralS2F`,
  `LiteralS2H`, `SamplerLiteral` are textually identical and are `def`s over the shared S2A header, so `exact` is a
  real defeq check. All 16 packaged modules match their locked `Target.lean` statements (whitespace-normalized).
- **`SamplerAlgebra` fields**: closure laws, the one-query step law, `agent_prob`, universal-prior dominance; none
  mentions optimality, ties or hitting. The literal witness realizes `mix`/`fixInput`/`hardcode` through bisection
  samplers, so the no-halting-hypothesis fields are honest.
- **G1/G2/F/G3 statements**: constants `2(b²+b⁻²)`, `2(b²+b⁻¹)`, `(b²+b⁻¹)`, `(1+b⁻³)`, `ln(1/(w₁w₂))`, `∀ k`,
  `[b·g − ε₁ − ε₂]_+²`, same-`v` security certificates, own-coordinate dominance/optimality — as ordered; the
  derivations of `E Σ D² ≤ ln(1/w)/(2b)` and of `2(b²+b⁻¹)` re-derived by hand. G3P now pins `|h| = N` and the
  pointwise gap; column best constant is `≈ (3/4)^N`, still `Θ(N)` in log.
- **NVA3F** is genuinely forced (prior ¼/¾, every on-path optimal policy is a strict non-tie at the root, count = 1,
  binding `w = ¼`). NVA3, NVA12, NVA12D satisfy their literal clauses.
- **BL** statement is mathematically right (query-closed `D` ⇒ outside machines never see changed coordinates);
  **BA** statement is right as "two distinct step ROs". B0-L2 (crossing continuity) is correct.
- **S1**: `ReflectiveBridge` is not trivially inhabited (re-checked that uniform `π` fails).
- HANDOFF §3 truth table content (ε < b/2 bounded; ε = b/2: 0 at w = 1, unbounded possible for w < 1; ε > b/2
  unbounded at w = 1) is consistent with the Lean statements.

## Appendix: the two missing compositions (compiled in the scratch clone, standard axioms)

```lean
-- T: transport between the textual copies, then TEPS at the literal instance
def tr {π} (S : Paper3.SamplerLiteral.SameO.SamplerAlgebra π) :
    Paper3.SamplerTargetEps.SameO.SamplerAlgebra π where
  Mach := S.Mach; mach_countable := S.mach_countable; prob := S.prob  -- … all 33 fields by projection
-- obtain ⟨O, cr, A, -, -, S, hopt, -⟩ := LiteralBridgeFinal.sampler_literal hK δ h0 h1
-- sampler_moving_target_eps _ (tr S) δ 0 … (fun h ρ he => by have h' := hopt h ρ he; rw [add_zero]; exact h') …

-- Literal headlines: from LitBridge's fields only
-- obtain ⟨O, -, hS, cr, -, A, M, -, hrep, hbel, habv, hopt⟩ := hLB
-- let S : ThresholdSemantics (policyOf O A) := { Index := Code, ζ := zeta cr, thr := fun s t => machKernel cr (M s t),
--   thr_replay := hrep, thr_below := hbel, thr_above := habv, wt := fun s t => wt (M s t), dom := le_tsum … }
-- exact oracle_conditional (policyOf O A) S δ hδ0 hδ1 hopt
```

Recommended minimum before release: add these two theorems (and the `M` halting clause) to `LiteralBridgeFinal`,
move the machine model and `SamplerAlgebra` to one shared module, rewrite the S2 row as in MAJOR-1, replace the §6
candidate route, and attach the actual build logs.
