<!-- A_attack · claude_code · 2026-12-10 17:27 -->

## Verdict: SOUND. I found no FATAL or MAJOR objection; citations, labels and scope need minor fixes

[inference] Of the analysis's mathematical steps, I could fully verify W1, W2's prefix-weight construction, the W3 posterior sampler and tournament, and both W4 arguments. They hold under our definitions. The problems are scope, overclaimed `[verified]` labels, one wrong class of comparators in W4, and a missing prior-art citation (Wyeth Thm 18). I could not confirm two cited Lean names (Objection 7). The mixing claim inherits W4's dependence on `finite_game_floors`, whose source is not in the context.

## Objections

**1. MINOR (W2 framing: is a repair needed, and does LTF's prior survive?).** The analysis calls W2 "REPAIRABLE" and builds a new grammar. The counterexample it gives only rules out the naive embedding T ↦ T∘f. It does not show that LTF's own prior fails.
- [verified: `wyeth2025_fulltext.txt` l.528–531, Thm 8, "there is an oracle pTM B_T estimating λ̄^O_T that is computably constructable from T"; l.560–573, Thm 9, λ̄^O_T = λ^O_{S(B_T,·)}] By these results, the wrapped completed law wrapKernel f λ̄^O_T is sampled by an almost-surely halting machine g_f(T), which is computable and can be made injective in T. Completion does not change an almost-surely halting sampler. So λ̄^O_{g_f(T)} = wrapKernel f λ̄^O_T exactly.
- [inference] Take the machine-indexed prior w(T) = 2^{-K(T)}, with duplicates. Then K(g_f(T)) ≤ K(T) + c_f, which gives SelfDom with emb = g_f and the uniform constant 2^{-c_f}.
- [inference] **The sharper fact the analysis missed:** with an environment-indexed prior w ∈ ΔM^O_refl, as literally written in LTF Cor 24, SelfDom fails formally. Take f constant, equal to the empty history's code. Any ν₁ ≠ ν₂ that agree at the empty history give wrapKernel f ν₁ = wrapKernel f ν₂. On a quotient there is one index per kernel, so emb cannot be injective. [verified: `ltf2016_fulltext.txt` l.370–372, "w ∈ ΔM^O_refl … prior probability distribution on M^O_refl"; `lean_Task1b2.lean` l.38–42, `Function.Injective emb`]
- **Repair:** Restate the W2 conclusion as follows. SelfDom holds for every code-indexed prior that has a computable injective wrapper transform. It fails for quotient-indexed priors when f is not injective. The new grammar is one convenient instance of the first case, not a necessity.

**2. MINOR (W3 labels overclaim LTF; Wyeth Thm 18 is not cited).**
- [verified: `ltf2016_fulltext.txt` l.412–413, "we assume that the action space A := {α, β} is binary"; l.372–379, Assumption 17(c), computable γ, Γ] LTF Thm 22 and Cor 24 do not cover m actions. They also do not cover O-dependent real δ.
- [verified: `wyeth2025_fulltext.txt` l.768–770, Thm 18, "For any environment ν whose conditionals are O-estimable, and any estimable discount normalization factor Γ_t, there is a rO-computable optimal strategy"; l.760–763, π*_ν "must be supported on argmax_a V*_ν(h_{<t} a)"; l.800–815, pairwise T_{αβ}] Wyeth already covers finite A, computable geometric δ, and support on argmax at every history, using the same pairwise-tournament idea. The analysis's m-action extension reproves Thm 18 and should cite it, not claim it.
- [inference] The label "[verified: ltf §3.2, Prop. 20 and Cor. 24]" on "the mixture is in the reflective environment class" overclaims. LTF Prop 20 concerns LTF's ξ: the completion of an lsc mixture over the quotient class (l.395–403). It does not concern ξ^O. The analysis's own rejection-sampler argument carries the claim, and that argument is correct. Relabel it [inference] and cite Wyeth Thm 15 and Thms 8–9 as the analogues.

**3. MINOR (W4 checks the wrong comparator class).**
- [verified: `BATCH5_H5_PAPER_PROOF.md` §2, l.31] In the formal H5-A, the comparator is "∃ h ρ, DetEst_𝒞 ρ ∧ …". No class Π appears.
- [inference] The policy-side hypotheses to check are therefore:
  - DetEst_{𝒞_O} contains the constant and 𝒞_O-pure policies (C1).
  - DetEst_{𝒞_O} is closed under `forceAction`: decidable equality on encodings, then C2 and C3.
- Both are immediate, but W4 instead checks closure of the sampler class Π_O. That is relevant only to the informal Π-version in `H5_COMPLETION_CRITERIA.md` §2.
- The `forceAction` semantics (does it force only at h?) was not checked against `ChronologicalPrior.forceAction`, which is not in the context files.
- **Repair:** Add the DetEst_{𝒞_O} closure check. Say which H5-A form, Π-form or DetEst-form, the "sole broken assumption" claim refers to.

**4. MINOR (Repair (a) is only a sketch).** [verified: `wyeth2025_fulltext.txt` l.1740–1747] Wyeth's fixed point attaches eval to configurations, using "extended machine/configuration".
- [inference] Repair (a) therefore holds at most for oracles produced by that particular fixed-point construction. It also needs a machine presentation in which the wrapper's post-preprocessing configuration is literally the child's initial configuration.
- It does not hold for an arbitrary reflective O satisfying LTF Def 2, as the analysis's own W2 counterexample shows.
- **Repair:** Label it a conjecture or construction sketch. The verdict table should not present it as an established alternative.

**5. MINOR (Gap 1 is misstated).**
- [inference] For W5, one δ is enough. H5-A's conclusion has the form ∃ε ∀δ, so one δ at which an exactly optimal policy exists, together with ¬DetEst, already shows that DetEst is where the theorem breaks.
- For non-computable δ the analysis's construction makes O, and hence 𝒞_O and ξ^O, depend on δ. This changes the ClosedClass instance, and the text should say so.
- The open part is genuine only if the completion criteria read "BRClosed(Π_O, ξ^O)" as holding for all δ with one fixed ξ^O. Then the order ∃O ∀δ∈[0,1) remains open, and the analysis is right that it does not establish it.

**6. MINOR (novelty and what W4 actually uses).**
- [verified: `AGENTS.md` §3] Novelty claims must carry [미확인] until checked against the literature. §3 of the analysis ("The additional result here…") does not.
- [inference] W4's ¬DetEst argument uses only CoversPure_{𝒞_O} and the ClosedClass fields, with δ fixed. SelfDom is never used; it is needed only for the δ-uniform ε in H5-A. The argument is the fixed-δ core of `task1b2_near_one_deterministic`, combined with Nachbar-style exploitation. The analysis should say this explicitly. As written, the claimed contribution ("embedding of every prior component under every preprocessor") reads as if W4 needed it.

**7. MINOR (unverifiable citations).**
- [verified: grep over context `lean_*.lean`] `forced_value` does not occur anywhere.
- `finite_game_floors` is used (`lean_Task1b2.lean` l.218, l.589), but its definition is not in the context. The positivity of g (min over counter-columns of the best stage reward) therefore rests on an uninspected lemma.
- `exists_pure_selector` exists (`lean_Core_Computability.lean` l.147). `baseBits`, `wrapBits`, `evalKernel` and `prior_wrap` exist (`lean_LSCUniversalMixture.lean` l.227–322).

**8. MINOR (W1 wording).** [verified: `BATCH5_H5_PAPER_PROOF.md` §1, l.16–19] `ClosedClass` has four fields, C1, C2, C3 and C5, and no C4. The task's "C1–C5" should be read that way. The analysis says "all four fields" without flagging the gap in the numbering.

## What is solid

- **W1.** [inference] 𝒞_O is defined as the total functions output by some probabilistic O-machine with probability 1, on canonical encodings. This is well defined and closed under C1–C3 and C5, because each input makes finitely many subroutine calls. It is the right reading of DetEst. The alternative reading, Wyeth's "O-estimable" (random output that is always within tolerance; `wyeth2025_fulltext.txt` l.539–542), is not a class of functions, and the optimal policy would satisfy it.
- **W2 counterexample.** [verified: `wyeth2025_fulltext.txt` l.1803–1816, "if A = {T} where T never halts, O′ can complete λ^O_T … in any arbitrary way"] The analysis's prescription of cutoffs on two oracle-free looping machines is legitimate. The commutation identity λ̄_{T∘f}(·|x) = λ̄_T(·|f(x)) is false in general.
- **W2 construction.** [inference] The construction is correct:
  - It totalizes the base nodes and totalizes again at each wrapper node.
  - The binary search keeps q in every interval when the sampler halts almost surely, including answers at ties.
  - The finite-tree rejection walk preserves the law, and zero-mass prefixes are never visited.
  - The weights are exact: the Kraft sum is S = ½ + S/2 = 1, and w_{wrap(k,i)} = 2^{-(k+2)} w_i, so the constant is uniform and emb is injective.
  - Kernel equality is exact by `kernel_eq_of_moveMass`.
  - It mirrors Batch 2's `evalKernel` and `prior_wrap`.
- **W3.** [inference] Every payoff-consistent history has E(h) > 0, because a pure opponent that replays the recorded moves is covered. So the expectimax tree never reaches a consistent history with zero evidence, and inconsistent histories can be decided from the rational payoff table. This is essential and correct.
  - The posterior rejection sampler is exact.
  - E(h) is estimable by binary search on a sampler that halts almost surely.
  - The champion-scan tournament returns only maximizers.
  - The recurrence matches the repository's normalized value. [verified: `lean_Task1b2.lean` l.383–389, `pure_value_step`]
  - δ = 0 needs separate handling. Under LTF Def 18 a calendar discount gives Γ_t = 0 later, so the stationary geometric family is required. [verified: `ltf2016_fulltext.txt` l.386–393]
- **W4.** [inference] Both arguments are correct:
  - DetEst gives a selector with mass ≥ 1/(2m).
  - The selector's pure refinement attains V* on every history it reaches.
  - Along the counter path the evidence converges to a positive limit. The refinement's value is at most 1 − E_{t+N}/E_t + δ^N → δ^N, while a deviation earns at least (1−δ)g·E_{t+1}/E_t. The deviating child has the same evidence, because kernels depend only on the history.
  - The "point masses ⇒ 𝒞_O-selector by prefix scan" argument correctly forces actual randomization at an exact tie at some reachable, positive-evidence history.
- **Relation to Wyeth's diagonal.** [verified: `wyeth2025_fulltext.txt` l.1146–1151] The analysis correctly separates Wyeth's class-level diagonal (¬Purity of P^O_refl) from the policy-level ¬DetEst of π*, and does not claim Wyeth's §8 Nachbar-condition statements as new.
- **W5 verdict.** [inference] Stands. Under the DetEst-form of H5-A, ClosedClass(𝒞_O), CoversPure, SelfDom (exact, uniform c) and BRClosed (for computable δ with one O) all hold, and only DetEst fails for π*.
