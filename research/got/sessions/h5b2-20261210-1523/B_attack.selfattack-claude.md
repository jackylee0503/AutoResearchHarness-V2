<!-- B_attack · claude_code · 2026-12-10 15:40 -->

## Verdict: REPAIRABLE

The core construction holds up. That covers the semantic definition of 𝒞_O, the repaired prior indexed by (machine, wrapper list) with completions wrapped, Lemma A, and the tournament built on our predictive ξ_P. None of the problems below is fatal.

What does not hold up is the analysis's account of *why* the naive approach fails, which reads more into the LTF text than is there. Two of the four novelty claims already appear in Wyeth et al. Most importantly, the "forced ties" corollary, which is the piece the criteria require ("show directly where Purity breaks"), is invalid as written.

## Objections

**1. MAJOR. The forced-ties corollary (W4) is a non sequitur, and its conclusion is mis-stated.**
- **The quantifiers don't match.** The assumption is that argmax Q*(h,·) is unique only at *reachable, positive-evidence* h. The argument then concludes "the tournament output would be almost surely constant at *every* h".
  - At histories π* never reaches, ties can remain. There the tournament can stay random, so π* is not DetEst, and B1 is not contradicted [inference].
- **"Every exactly optimal policy is a point mass on argmax" does no work.** B1 constrains π*, which randomizes. It says nothing about an unnamed point-mass policy unless that policy is shown to be DetEst.
- **A tie is not the same as randomization.** Under Wyeth Def 7, the oracle must answer 1 for p < q_α and 0 for p > q_α, but at p = q_α *exactly* it may answer anything, including deterministically [verified: wyeth l.479–480, 493–494, "allowed to randomize when p = q_α"].
  - So "the optimal policy randomizes only there" does not follow.
  - What B1 actually forces is a reachable h where the oracle's answer at the tie is *genuinely non-degenerate*, that is, O_1(T_{a,a′}, h, ½) ∈ (0,1) on the tournament path. That is stronger than a tie.
- **Repair.**
  - Define π′(h) by recursion on prefixes (C5): if every own action in h equals π′'s choice at that prefix, output the tournament winner; otherwise output action 0.
  - Suppose the tournament output were almost surely constant at every π′-consistent h. Then π′ is DetEst_{𝒞_O}. Evidence is positive everywhere, so reachable = consistent, and π′ is exactly optimal at reachable h. B1 then gives a contradiction.
  - Conclusion: there is a π′-consistent history where the tournament output is not almost surely constant [inference].
- **The criterion is not met.** H5_COMPLETION_CRITERIA requires showing the break point *directly* ("Purity가 깨지는 지점을 직접 보여야 한다") [verified: H5_COMPLETION_CRITERIA l.46]. The repaired corollary is still non-constructive (G6), and it *depends on H5-A* (G1), which is circular for a "direct" witness. A concrete instance, e.g. RPS at δ = 0 with an explicit tie history, is needed before the B2 row can close.
- **Novelty.** Wyeth already states that agents "randomize only if the (subjective) values of both actions are exactly equal" and that the oracle "has enough influence … that the values of two actions … can be made exactly equal" [verified: wyeth l.1156–1157, 1166–1169]. So novelty claim (iii) shrinks to "for our hypotheses / every O". It must be marked [미확인], and Wyeth must be cited.

**2. MAJOR. W2 misdiagnoses why the naive self-dominance fails, and overstates the "refutation" of LTF.**
- **The real structural break is that LTF's prior is a distribution on a set of environments.** LTF writes "w ∈ Δ𝕄^O_refl", a prior on the *set* 𝕄^O_refl = {λ̄_{T1}, λ̄_{T2}, …} [verified: LTF l.363–372].
  - If Index is that set and kernel = id, exact SelfDom forces emb = wrapKernel f.
  - wrapKernel f is non-injective whenever f is (e.g. `cut`). That clashes with `Function.Injective emb` [verified: lean_LSCUniversalMixture l.35] *regardless of how completion behaves*.
  - The analysis never mentions this. It is the first thing a referee hits when told that "LTF's ξ satisfies our SelfDom".
- **The counterexample does not refute LTF's sentence.** LTF says machines that run other machines "will be completed in the same way" [verified: LTF l.196–199]. In context this concerns a machine that runs another machine's *completion* through O (the universal-machine remark). That is precisely Lemma A applied to C(T), not raw composition T∘M.
  - So novelty (i), "LTF's informal commutation is false in general", should be rephrased: raw-wrapper commutation can fail, and the completion-wrapper does commute.
- **(b′) is not a modification of LTF's class.** C(T)∘N∘M_f is itself a probabilistic O-machine. So with a *code-indexed* Solomonoff prior 2^{-K(T)}, emb(T) := ⌜C(T)∘N∘M_f⌝ works *inside* 𝕄^O_refl, with constant 2^{-O(|c|)} [inference]. The repair is "index by codes, and embed with a completion-wrapper", not a new prior.
- **G3 is not really a gap.** Freezing coordinates whose feasible set is all of Δ(A) leaves a convex, compact, upper-hemicontinuous restriction. But since the positive result does not need the counterexample, drop it or move it to a remark.

**3. MAJOR. The oracle definition and the LTF results are mixed; "Cor 24 applies verbatim" is wrong.**
- **The analysis fixes Wyeth's n-ary step-reflective oracle** [verified: wyeth l.467–480].
- **LTF's Def 2 / Prop 20 / Thm 22 / Cor 24 are stated for something else:**
  - a binary alphabet X = {0,1} [verified: LTF l.155];
  - binary actions, "A := {α, β}" [verified: LTF l.412–413];
  - an oracle that may randomize anywhere in [λ(1|x), 1−λ(0|x)], not just at a threshold [verified: LTF l.141–148; wyeth l.508–512 contrasts the two definitions].
- **Consequences:**
  - Under LTF's definition there is no canonical threshold q(T,x). The completion is E[p*] of a *particular* binary search [verified: LTF l.179–189], so "C(T)'s law is exactly q" is only meaningful for step oracles.
  - Our setting mixes queries about Fin n-valued kernels and binary coins T_{a,a′}, with agent actions in Fin m. That needs Wyeth's *typed* oracle [verified: wyeth l.1108–1120, App. C].
  - Thm 22's proof is binary. Your tournament is a new m-ary argument, not LTF's.
- **Repair.** State everything for typed step-reflective oracles. Cite Wyeth App. C for existence. Present W3(vi) as an independent proof that only *mirrors* Thm 22. Delete "verbatim" and the [verified] tag on Cor 24's applicability.

**4. MINOR. Mis-citations to the Lean files.**
- **forceAction.** "forceAction definition [verified: lean_Task1b2 l.1236–1240]" points to the `forced_value` lemma (statement l.1235–1240), not to the definition [verified: lean_Task1b2 l.1235–1240].
- **exists_exact_bayes_optimal.** It is only *used* at lean_UniversalLSC l.107, for `rpsGame` [verified]. Its definition is not in context.
  - "For any P and any G" is [inference] from the call shape.
  - The degeneracy caveat (BRClosed holds for Π = all policies) needs it to be general. Check the signature before writing it into the criteria.

**5. MINOR. Prior mass = 1 is not needed for our value notion (W3(iii), novelty (iv)).**
- Our predictive is predictReal = E(hb)/E(h) [verified: lean_Task1b2 l.1239 uses `G.predictReal P h b`]. This is a probability distribution whenever every kernel is a measure, whatever the total weight [inference].
- Mass = 1 only matters for identifying LTF's ξ̄ with ξ_P. With prior mass < 1, LTF's first-step conditional sums to less than 1, and O fills in the rest [verified: LTF l.385–399, footnote 2 l.411–413].
- So (iv) is bookkeeping, not a contribution. S = 1 is correct, though: S = ½ + S/2 [verified algebra; Lean only proves ≤ 1 at l.295–299].

**6. MINOR. Choice of δ and computability of G.**
- **δ = 0 is the cleanest witness.**
  - At δ = 0, LTF has Γ_t = 0 for t ≥ 2, so "V := 0" [verified: LTF l.393]. The analysis correctly does not use Γ here.
  - Q* is then just Σ_b ξ_P(b|h)·payoff(a,b), and no Lemma 23 limit is needed.
  - One δ is enough to break H5-A's ∀δ conclusion.
- **G's payoffs must be O-estimable.**
  - The payoff type of `RewardableZeroCounterGame` is not in context. History rewards are `RationalCode` [verified: decodeHistory l.11], which suggests rational payoffs.
  - If payoffs can be arbitrary reals, Q* is not RandEst for every G. The witness should then fix rational payoffs (e.g. RPS) [inference].

**7. MINOR. The independence of oracle calls is mis-sourced.** LTF l.161–169 says oracles are probabilistic, not that calls are independent. Wyeth l.464 says "(independently) randomize" [verified]. C2, C5 and Lemma B all rest on this, so cite Wyeth.

**8. MINOR. Missing consistency check against H5-A′.**
- Batch 5 §4 claims the 𝒞-version of A′ is "the same proof" [verified: BATCH5 l.70]. If that held for 𝒞_O, every almost-surely-halting O-sampler would be DetEst_{𝒞_O}. Then Π_O ⊆ DetEst and B2 would collapse.
- A′ does not carry over to reflective oracles. Its q_k counts coin strings, and you cannot enumerate oracle randomness that way, because tie probabilities are not 𝒞_O-computable.
- B2 should say explicitly that A′ fails for reflective oracles. That *is* the formal break point, and Batch 5's remark should be restricted to deterministic X.
- Wyeth already flags exactly this: "because the oracle O may be probabilistic, it is not clear that the ⇐ direction still holds" [verified: wyeth l.452–457].

**9. MINOR. Novelty (ii) overlaps with Wyeth's terminology.**
- Wyeth already separates "O-sampled" from "O-estimable" conditionals [verified: wyeth l.452–462].
- "An almost-surely-halting sampler is RandEst" is Lemma A plus binary search; it is folklore-level.
- Keep (ii) as [미확인], with Wyeth §3 cited.

**10. MINOR. Bookkeeping in W2 (partly in G5).**
- The base-code output convention (machine output ↦ Fin n) and N = encode ∘ decodeHistory must be fixed.
- Without a `zeroKernel` fallback, *every* code must decode to a machine.
- CoversPure needs the base machine's output to be the Fin n symbol itself; it does not go through the kernel of a wrapper.

## What is solid

- **ClosedClass fields.** There is no C4; the fields are C1, C2, C3, C5 [verified: BATCH5 l.15–19; BATCH3 l.27–32].
- **𝒞_O.** The semantic definition (output almost surely constant, internal coins allowed) is closed under C1, C2, C3 and C5 by intersecting almost-sure events, given independent oracle calls [inference; Wyeth l.464].
- **Lemma A.** An almost-surely-halting T has q(T,x) = λ_T(·|x) [verified: wyeth l.488–494 plus Σ_α q_α = 1].
- **Repaired prior.** With the composite C(mach p)∘N∘M_c, exact kernel equality holds for *every* p, the constant 2^{-|wrap c|} is uniform, and emb is injective. This is the same template as `prior_wrap` [verified: lean_LSCUniversalMixture l.317–339].
- **CoversPure** follows from Lemma A.
- **Positive evidence** holds everywhere, because a uniform-random base machine is included.
- **Computing Q*.**
  - The exact-bias coin T_{a,a′} is the Thm 22 idea [verified: LTF l.414–444].
  - Valid random intervals, then the tournament, then a policy greedy at *every* history. That is stronger than BRClosed and matches Def 19's "for all histories" [verified: LTF l.395–400].
- **Bellman form.** It matches `forced_value` / `pure_value_step` [verified: lean_Task1b2 l.383–389, 1235–1240].
- **Π_O.** Π_O = RandEst_O contains DetEst, constant and 𝒞_O-pure policies, and is closed under forceAction. π* ∉ DetEst follows from B1, conditional on H5-A (G1).
- **Degeneracy caveat.** BRClosed with Π = all policies is trivial, so the B2 row must fix Π_O = RandEst_O. This is an important correction to the criteria, subject to Objection 4's signature check.
- **No overclaim on the headline.** It correctly does not claim "reflective oracles violate only Purity" as new [verified: wyeth l.1123–1151].

**Net:** the verdict "DetEst is the only break" stands under our hypotheses, conditional on G1 (H5-A for an arbitrary ClosedClass). Fix Objections 1–3 before red-team PASS. The B2 row also stays open until a concrete tie-randomization history is exhibited.
