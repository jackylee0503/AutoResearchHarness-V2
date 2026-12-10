<!-- B_analysis · claude_code · 2026-12-10 15:32 -->

# H5-B2: does a reflective-oracle witness exist in which DetEst is the only assumption that fails?

**Short answer:** yes, with two qualifications.
1. The prior has to be built by wrapping *completed* machines. If you wrap raw machines, which is the informal reading of LTF's "completed in the same way", self-dominance can fail. I give a counterexample in §2.
2. The policy class Π_O has to be fixed in advance as the policies with a randomized O-estimator. Otherwise B2 is vacuous, because Π = "all policies" already satisfies BRClosed with no oracle at all.

Two smaller notes on the sources:
- The sources list only C1, C2, C3 and C5; there is no C4 [verified: BATCH5 §1 l.15–19; BATCH3 §2 l.29–32]. I check those four.
- Everywhere below, "DetEst" means DetEst_{𝒞_O}.

## 0. Verdict table

| | Verdict | Conf. | One line |
|---|---|---|---|
| **W1** | HOLDS | 95% | 𝒞_O = functions computed by a probabilistic O-machine whose output is almost surely one fixed value. C1, C2, C3 and C5 follow by composing almost-sure events. |
| **W2** | REPAIRABLE | 90% | LTF's prior, embedded by T ↦ T∘f, can fail exact SelfDom (counterexample below). Repair: the index records (machine, wrapper list), and each wrapper is applied to the *completion machine* C(T). That composite halts almost surely, so it is its own completion and the kernels are exactly equal. Repair (a) is circular and not needed. |
| **W3** | HOLDS for every O-computable δ (e.g. rational) | 85% | Take LTF Thm 22's construction and apply it to *our* normalized posterior predictive, not to LTF's ξ̄. The two coincide once prior mass = 1 and every kernel is a measure, which the repaired prior guarantees. Lemma 23 needs the "random but always-valid interval" notion made explicit. |
| **W4** | HOLDS | 90% | Π_O = O-samplable policies = policies with a randomized O-estimator. It contains every DetEst policy and is closed under forceAction. π* ∉ DetEst by B1. Corollary: exact Q*-ties are forced at some reachable history. |
| **W5** | DetEst is the only break | 80% | Conditional on H5-A being proved for an arbitrary ClosedClass. Π_O and DetEst differ in exactly one respect: the estimator's output only has to be *almost surely correct*, not *almost surely constant*. |

## 1. Definitions

**Oracle.** O is an n-ary reflective oracle in Wyeth's form. For each machine T and input x there is a completion q(T,x) ∈ Δ(A) with λ^O_T(α|x) ≤ q_α. The oracle answers O_α(T,x,p) = 1 if p < q_α and 0 if p > q_α, and may randomize only at p = q_α [verified: wyeth2025 l.470–480, 488–498]. Each oracle call is an independent fresh sample [verified: wyeth l.483–487; LTF l.161–169].

**Completion.** λ̄^O_T(·|x) := q(T,x). C(T) is the machine that draws U uniformly at random bit by bit and binary-searches the thresholds O_α(T,x,·) until it can place U. C(T) halts almost surely and its raw output law is exactly q(T,x) [inference; cf. LTF §2.2 l.175–194].

**𝒞_O.** For Primcodable α, β, a function f : α → β is in 𝒞_O iff there is a probabilistic O-machine M_e with Pr[M_e^O(enc a) halts with output enc(f a)] = 1 for every a. Internal coins are allowed; only the output must be almost surely constant.
- A weaker, syntactic subclass is "machines whose queries all land outside the tie points".
- That subclass is also closed under C1–C5, but I use the semantic definition.

**Randomized estimability (RandEst).**
- A real v is RandEst_O if some probabilistic O-machine, on input k, halts almost surely and *every* output is a rational within 2^{-k} of v. The output itself may be random.
- A policy π is RandEst_O if π(h)(a) is RandEst uniformly in (h, a).
- DetEst is the special case where the estimator lies in 𝒞_O, i.e. its output is almost surely constant [verified: BATCH5 §1 l.23].

**Prior ξ^O.** It reuses the Batch 2 index language: Valid prefix codes base(k) and wrap(k)++p [verified: lean_LSCUniversalMixture l.227–233]. Here base(k) is the k-th probabilistic O-machine code (decoding is total), and wrap(k) is the k-th O-machine code M_k used as a wrapper.

- mach(base T) := T
- mach(wrap c ++ p) := C(mach p) ∘ N ∘ M_c, i.e. run M_c, then N, then the completion machine of mach p. N is the Primrec map that normalizes rational codes, so that it implements encode ∘ decodeHistory.
- kernel(p)(h)(b) := q_b(mach p, enc h). Every kernel is a measure.
- weight(p) := 2^{-|p|} on Valid codes. The total weight is exactly 1, since S = ½ + S/2. The Lean proof only shows ≤ 1 [verified: l.295–299], so S = 1 is [inference]. The tail weight is computable.
- The machine "play uniformly at random" is a base component, so the evidence E(h) > 0 at every h.

**Π_O.** The policies π for which some probabilistic O-machine, on input enc h, halts almost surely and outputs a with probability exactly π(h)(a).

## 2. Proofs and refutations

### W1. 𝒞_O is a ClosedClass

- **C1:** use a machine that makes no oracle queries.
- **C2:** run M_f, then run M_g on its output. Pr[M_f = f(a)] = 1. Conditional on that, Pr[M_g = g(f a)] = 1. The intersection still has probability 1.
- **C3:** run both machines in sequence and pair the outputs.
- **C5:** for input (a, k), run s, then t k times. Each of the k+1 stages is an almost-sure event, so the finite intersection is almost sure. Induction on k.

D1–D5 then follow as derived rules, as in 3A §2 [verified: BATCH3 l.34–39]. This uses that all members are total functions, which holds by definition.

Note on the "free region" worry: a member of 𝒞_O may query at tie points, as long as its *output* does not depend on the answer. The semantic definition is what makes C2 work without any analysis of individual queries [inference].

### W2. Covering pure opponents and exact self-dominance

**Lemma A (completion fixes almost-surely-halting machines).** If T^O halts almost surely on x, then q(T,x) = λ^O_T(·|x).

*Proof.* We have Σ_α λ_T(α|x) = 1 and λ_T(α|x) ≤ q_α with Σ_α q_α = 1. That forces q_α = λ_T(α|x) for every α [verified: wyeth l.488–494, "consistent with q_α = λ^O_T"]. ∎

**Lemma B (raw semimeasures compose).** For any machines M and T:
λ^O_{T∘M}(b|x) = Σ_u Pr[M^O(x) = u] · λ^O_T(b|u).

*Proof.* This is the law of total probability over runs. Oracle calls are fresh samples, so the oracle answers T receives are distributed the same whether T runs on its own or after M. ∎ [inference]

**Counterexample to the naive commutation.**
- Let T_∅ be a machine that never halts, so λ ≡ 0. Let T′ = T_∅∘M_id, where M_id computes the identity but is a different code.
- For both machines every q is admissible. Freeze q(T_∅,x) = δ_0 and q(T′,x) = δ_1 for all x.
- Those coordinates have constraint set Δ(A) for every O. So the fixed-point existence proof (Wyeth App. C / FTC15) restricted to the face where they are frozen still applies, and a reflective oracle with these answers exists [inference; this is gap G3].
- Then λ̄_{T′}(·|x) = δ_1 ≠ δ_0 = λ̄_{T_∅}(·|id x).
- Replace id by a nontrivial f ∈ 𝒞_O (e.g. Batch 2's `cut`) and use the same freezing. Then kernel(T∘f) ≠ wrapKernel f (kernel T). So **emb(T) = T∘M_f does not witness SelfDom** in LTF's 𝕄^O_refl.

The only basis LTF offers for commutation is the informal sentence "completed in the same way" [verified: LTF l.196–199]. Their Definition 2 leaves free-region answers unconstrained [verified: LTF l.141–148].

**Repair (b′).** Fix f ∈ 𝒞_O, computed by a code c. Set emb(p) := wrap(c) ++ p.
- This is injective, and weight(emb p) = 2^{-|wrap c|}·weight(p). So the constant is uniform and equal to 2^{-|wrap c|}, the same as in Batch 2 `prior_wrap` [verified: l.317–332].
- **Kernel equality:** mach(emb p) = C(mach p)∘N∘M_c. M_c outputs f(enc h) almost surely, N is deterministic, and C(mach p) halts almost surely. So the composite halts almost surely.
- By Lemma A, then Lemma B, then the definition of C:
  kernel(emb p)(h) = λ_{composite}(·|enc h) = q(mach p, N(f(enc h))) = kernel(p)(decodeHistory(f(enc h))) = (wrapKernel f (kernel p))(h).
- This is **exact equality for every p**, including codes p whose own wrappers are "bad" (not almost-surely constant), because those kernels are still completed measures. This matches `PreprocessorSelfDominating` [verified: l.30–38].

**CoversPure.** If move ∈ 𝒞_O is computed by M, then M halts almost surely with output move(enc h). By Lemma A, kernel(base M)(h) = δ_{move(enc h)} = ofPureOpponent. Its weight is > 0 [verified: definition at l.23–27].

**Why not repair (a)?** "Choose O consistent on wrapper queries for all f ∈ 𝒞_O" is a fixed-point condition on O whose index set (the good codes) depends on O itself. I see no clean existence argument, and (b′) makes it unnecessary [inference].

**Is ξ^O still an LTF prior?** Every kernel is λ̄ of some O-machine, and the weights are computable. So ξ^O is a Bayes mixture over an enumeration of 𝕄^O_refl with a lower-semicomputable prior. That is the form Corollary 24 assumes [verified: LTF l.361–379, 452–456].

### W3. BRClosed for Π_O, at every O-computable δ ∈ [0,1)

**(i) Encoding the game.** Our game becomes an LTF environment with ν(e|h a) = κ(h)(b)·[r = payoff(a,b)] for percept e = (b, r).
- Actions and percepts are finite, and rewards lie in [0,1] (Assumption 17a–b) [verified: LTF l.372–377].
- Our kernel does not depend on a_t, which is a special case of LTF's environments.

**(ii) Discounting.** Take γ_t = δ^{t−1}, so Γ_t = δ^{t−1}/(1−δ). Definition 18 then becomes V(ha) = Σ_e ν(e)·[(1−δ)r + δV(hae)] [verified: LTF l.380–393].
- This is exactly the Bellman form of our `normalizedValue` [verified: `forced_value`, lean_Task1b2 l.1236–1240; `pure_value_step` l.383–389].
- At δ = 0, LTF's convention "V := 0 when Γ_t = 0" does not match our myopic value. I therefore argue directly from our recursion and do not use Γ.
- Assumption 17c becomes "δ is O-computable", which holds for rational δ. One δ is enough for a witness.

**(iii) Which environment.** LTF's posterior divides by the completed ξ̄ [verified: LTF l.385–390].
- If prior mass < 1, the missing mass is completed by O. Then ξ̄ differs from our normalized predictive ξ_P(b|h) = E(hb)/E(h), and Cor 24's policy is optimal for the *wrong* environment.
- In the repaired ξ^O, prior mass = 1, every kernel is a measure, and E(h) > 0 everywhere. So ξ = ξ̄ = ξ_P, and Cor 24 applies verbatim [inference].
- The argument below re-derives the result directly anyway.

**(iv) ξ_P is RandEst_O.**
- Each kernel(p)(u)(b) = q_b(mach p, u) is RandEst: binary-search the thresholds O_b(mach p, u, ·). Answers are deterministic away from q_b, and at q_b either answer leaves a valid interval.
- E(h) is a sum over p of products of such terms. Truncate at depth L, and the tail weight is computable and ≤ 2^{-L}-small.
- E(h) > 0, so the ratio is RandEst.

**(v) V* and Q* are RandEst.**
- The finite-horizon expectimax V*_k uses only sums, products and max of RandEst reals. For max, use the interval [max of lower ends, max of upper ends], which is valid.
- The error is |V* − V*_k| ≤ δ^k.
- This is LTF Lemma 23 [verified: l.469–490], with the step "enumerate rationals above and below" made precise. Their enumerations are random, so the claim is about valid *random* intervals [inference].

**(vi) Coins and the tournament.**
- For actions a and a′, let T_{a,a′} draw U and refine RandEst intervals for v = (Q*(h,a) − Q*(h,a′) + 1)/2 until U can be placed. U is independent of the intervals, so the machine halts almost surely and λ_{T_{a,a′}}(1|h) = v exactly. This is the construction in the Thm 22 proof [verified: LTF l.414–444].
- Policy π*: run a knockout tournament over Fin m. "a′ beats a" iff O_1(T_{a,a′}, h, ½) = 0. Strict comparisons are answered deterministically by Lemma A. At ties either outcome is fine.
- The winner always attains max_a Q*(h,a). That gives m − 1 oracle calls, so π* halts almost surely and lies in Π_O.
- π* is greedy with respect to Q* at *every* history. With rewards in [0,1] and δ < 1, the standard contraction argument gives V^{π*} = V* ≥ V^ρ for every policy ρ.
- This is stronger than BRClosed, which only needs reachable, positive-evidence histories. It also matches LTF Definition 19, "for all histories" [verified: l.395–400]. For agreement with the Lean value, see `exists_exact_bayes_optimal` [verified: lean_UniversalLSC l.87–90, 107].

### W4. Policy-side hypotheses

- **Constant and 𝒞_O-pure policies are in Π_O:** run the selector's machine; the output is almost surely constant.
- **Closed under forceAction:** if enc h = h₀, output r; otherwise run π's machine. The definition is [verified: lean_Task1b2 l.1236–1240; BATCH3 l.54].
- **DetEst ⊆ Π_O:** sample by comparing a uniform U with the deterministic approximations. **Π_O = RandEst_O:** a sampler gives an estimator by binary-searching on "output 1 iff the action is a", and an estimator gives a sampler by the U-comparison. So Π_O differs from DetEst only in dropping "almost-surely-constant output".
- **π* ∉ DetEst:** W1–W3 put us inside H5-B1's hypotheses, and B1 gives the contradiction [verified: BATCH5 §3 l.43–45].

**Corollary (exact ties are forced).** Suppose at every reachable, positive-evidence h the maximizing action of Q*(h, ·) were unique.
- Every exactly optimal policy is a point mass on argmax Q* there, because putting mass on a strictly worse action loses value.
- The tournament output would then be almost surely constant at *every* h: ties between non-maximal actions are later beaten strictly by the maximum.
- So the selector would be in 𝒞_O and π* would be DetEst (via C1–C3), contradicting B1.

Hence ξ^O forces an exact Q*-tie at some reachable, positive-evidence history, and the optimal policy randomizes only there, through non-deterministic oracle answers [inference]. This pins down where Purity breaks for the *optimal* policy itself. The tie location is obtained non-constructively (gap G6).

Wyeth's diagonal policy π_diag(æ_{<t}) = 1 − flip(O(T_t, æ_{<t}, ½)) [verified: wyeth l.1147–1151] lies in Π_O. It beats every 𝒞_O selector: if T_t is almost-surely deterministic, the oracle's answer is forced. That shows a class-level failure of Purity_{𝒞_O}. π_diag is not an optimal policy, though.

## 3. W5 verdict and novelty

**Verdict.** Assuming H5-A holds for an arbitrary ClosedClass, the witness is (O any reflective oracle, 𝒞_O, repaired ξ^O, Π_O = RandEst_O, rational δ):
- every prior-side assumption of H5-A holds at full strength (exact kernel equality, uniform constant c);
- every policy-side assumption holds except DetEst;
- BRClosed holds with our value notion.

So **the break point is exactly "deterministic → randomized estimator"**. Stated precisely: the estimator's output must be almost surely correct but need not be almost surely constant.

**A caveat the completion criteria must take into account.** BRClosed(Π, P) is trivially true for Π = all policies, for *any* P [verified: `exists_exact_bayes_optimal`]. So without a reflective oracle, Π = all policies plus the Batch 2 prior already "breaks only DetEst".

B2 therefore has content only if Π_O is required to be an O-computational class. I recommend writing **Π_O = RandEst_O** into the H5-B2 row. Otherwise §3-1 of the criteria (the richness check) does not catch this degenerate witness [inference].

**Relation to prior work.**
- **Wyeth §8** [verified: l.1123–1151] gives four things informally:
  - Learnability via a dominant prior;
  - Caution and Symmetry because the *policy class* is closed under computable modifications;
  - Consistency as their target;
  - violation of Purity via π_diag.
- **Our hypotheses are strictly stronger in three ways:**
  1. SelfDom is a *prior-side* exact kernel identity with a uniform constant. It is false for the naive LTF embedding (W2 counterexample).
  2. The ε is uniform over δ, and optimality holds at every reachable history in an arbitrary RewardableZeroCounterGame.
  3. We use DetEst rather than Purity.
- **Nachbar 1997/2005** is the prototype of B1: Learnability + CS + Purity ⇒ ¬Consistency.

**Candidate new contributions** (novelty [unverified] until checked against the literature):
- (i) Lemma A + (b′): LTF's informal commutation is false in general and true for wrapped completions.
- (ii) Π_O = RandEst_O ⊋ DetEst, a one-axiom difference.
- (iii) The forced-ties corollary *for the Bayes-optimal policy itself*. Wyeth only exhibits π_diag.
- (iv) Making Cor 24 match a normalized-posterior value requires prior mass = 1 with measure kernels.

The headline "reflective oracles violate only Purity" is **not** claimed as new.

## 4. Gaps, ranked by severity

1. **G1 (high, external dependency).** Everything is conditional on H5-A being proved for a general ClosedClass; Lean is still pending. B1, and so ¬DetEst for π*, inherit this.
2. **G2 (medium-high).** No formal model of probabilistic oracle machines exists yet (independent fresh calls, the RandEst calculus, the exact-bias coin from random-but-valid intervals). This also patches LTF's Lemma 23 informally rather than formally.
3. **G3 (medium, affects only the counterexample).** Existence of a reflective oracle with frozen free-region answers (restricted Kakutani). If it fails, the naive embedding may happen to work for some O. The positive repair does not depend on G3.
4. **G4 (medium).** The Lean `normalizedValue` must be shown to equal the Bellman value for ξ_P, and the greedy tournament policy must be shown to attain it. Only `forced_value` and `exists_exact_bayes_optimal` exist today.
5. **G5 (low).** Bookkeeping:
   - the n-ary alphabet: use Wyeth App. C, not binary LTF;
   - N must implement encode ∘ decodeHistory;
   - total weight = 1 is my computation, since Lean only proves ≤ 1;
   - every machine code must decode (no `zeroKernel` fallback, cf. l.265, 302).
6. **G6 (low).** The tie history in the corollary is obtained by contradiction, not constructed.
7. **G7 (low).** δ must be O-computable. An irrational δ needs a per-δ oracle O_δ that encodes δ in a free region (which depends on G3).
8. **G8 (open, not required).** Whether 𝒞_O ≠ Computable for a given O. It would make the "the oracle matters" narrative sharper, but B2 does not need it.
