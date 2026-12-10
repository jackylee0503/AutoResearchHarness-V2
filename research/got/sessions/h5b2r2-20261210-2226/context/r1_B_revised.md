<!-- B_revised · claude_code · 2026-12-10 17:30 -->

# H5-B2 revision after the referee report: DetEst is the only assumption the reflective-oracle witness breaks

**Overall:** I accept the referee's REPAIRABLE verdict. All five objections lead to changes, and none of them removes the witness. Two changes matter most:
- The proof that the optimal policy π\* is not DetEst is now direct (referee's objection 4). It no longer depends on H5-A, which has not been proved yet. Gap G1 only affects the B1 route now.
- One of my earlier gaps (G3) closes. While checking objection 1, I found that Wyeth's Appendix C proves the oracle-extension step my counterexample needed.

## Response to the referee

### Objection 1 (W2, raw-wrapper counterexample; repair (a)): part FIXED, part CONCEDED

**FIXED: my gap G3 is closed.**
- Wyeth App. C, "Reflectivity on subsets", proves the oracle-extension step I needed [verified: wyeth2025 l.1803–1816]. Take a closed set A of machines that only query machines in A. Any oracle O′ that is reflective on A extends to a reflective oracle O that agrees with O′ on A. The text explicitly allows A = {T} with T never halting, completed "in any arbitrary way".
- Apply this with A = {T_∅, T′}: two oracle-free, never-halting codes (configurations, with the input folded in as at l.1746–1747), where T′ is the raw wrapper of T_∅. A is closed because neither machine makes oracle calls.
- Take n ≥ 2 and prescribe q(T′, x) = δ₁ and q(T_∅, y) = δ₀ for all x and y.
- Wyeth also says directly that one semimeasure "can be completed in different ways" depending on the code [verified: l.522–526].
- The counterexample is therefore fully sourced. It refutes the raw-wrapper embedding T ↦ T∘M_f [verified: Wyeth App. C + inference for the instantiation].
- The referee's scoping is correct: this does not show that no other embedding exists for the same prior. See the note under §2 W2.

**CONCEDED: repair (a) is not circular.**
- I called it circular. It is not, for oracles built by Wyeth's configuration fixed point. That construction imposes eval′(T) = eval(N) on deterministic steps, and the coin and oracle-call averages, on every configuration [verified: l.1732–1743].
- Suppose a compiled wrapper runs M_f and then jumps to T's actual start configuration on N(f(x)). Unrolling s steps expresses eval(wrapper) as an average of eval(start configurations), plus mass that is still running f, bounded by Pr[M_f not halted by step s]. That bound tends to 0 for f ∈ 𝒞_O [inference].
- So (a) works for that construction. It depends on which oracle construction and which compiler are chosen, so I keep (b′) as the main repair, because it works for **every** typed step oracle.

### Objection 2 (truncation bound): CONCEDED on the bound, REBUTTED on total mass

- **Conceded.** "Tail weight ≤ 2^{-L}" is false.
  - baseBits k has length k+2 [verified: lean_LSCUniversalMixture l.186–187, 227].
  - So the only valid code of length ≤ 2 is baseBits 0, with weight ¼. Truncating at length 2 leaves ¾ omitted, not 2^{-2}.
  - Fix: truncate at bit length L, which gives a finite set. The exact omitted mass is the rational 1 − Σ_{|p|≤L} 2^{-|p|}. Increase L until it is below the target error.
- **Rebuttal on total mass = 1.** My one-line algebraic proof is correct; it does not need the referee's bit-stream argument.
  - Every valid code is uniquely either base k or wrap k ++ p with p valid. Uniqueness comes from `valid_wrap_iff` and `unary_append_eq` [verified: l.223–245].
  - Both baseBits k and wrapBits k have length k+2.
  - Hence S = Σ_k 2^{-(k+2)} + Σ_k 2^{-(k+2)}·S = ½ + S/2.
  - S ≤ 1 is finite [verified: `dom_total` l.295–299], so S = 1 [inference].
  - The referee's argument (a fair bit stream almost surely yields a finite valid code) is an equivalent alternative.

### Objection 3 (W3, "Cor 24 applies verbatim"): CONCEDED, with the referee's fix adopted

- LTF's Thm 22 proof is binary-action [verified: ltf2016 l.402–413]. I now cite **Wyeth Thm 18** instead. It needs O-estimable environment conditionals and an estimable Γ_t, explicitly covers rational geometric γ, and uses a tournament over larger action sets [verified: wyeth l.768–770, 789–792, 834–836].
- I adopt the referee's environment encoding:
  - legal histories are those whose rewards agree with G.payoff;
  - illegal histories get a computable fallback;
  - the predictive p(b|h) = E(h·(a, b, payoff(a,b)))/E(h) does not depend on a.
- My claim that "prior mass 1 and measure kernels are *needed* for ξ̄ = ξ_P" is true of LTF's completed mixture but no longer carries any weight. We apply Thm 18 to ξ_P directly, and a constant rescaling of the weights cancels.
- **δ = 0 correction.** Wyeth's γ_t is indexed by absolute time. With γ_t = 0^{t−1}, Γ_t = 0 for t ≥ 2, and Wyeth then treats every action as equally good [verified: l.797–799]. Our normalized value at δ = 0 is the myopic stage payoff at *every* history. The two disagree, so δ = 0 needs the direct one-step tournament.
- For δ ∈ (0,1), (1/Γ_t)Σ_{i≥t} γ_i r_i = (1−δ)Σ_k δ^k r_{t+k}, so the two notions agree [inference].
- The witness now uses a rational δ ∈ (0, δ\*). The bound δ\* is given in §0.

### Objection 4 (W4, diagonal vs. optimal policy; the tie argument): CONCEDED and FIXED

- **Conceded.** My tie corollary was wrong. Uniqueness of the argmax at reachable histories does not make the tournament almost surely constant at *unreachable* histories. So "π\* ∈ DetEst" did not follow.
- **Fixed, using both of the referee's arguments.**
  - (i) A direct ¬DetEst proof at small δ. This is the Task1b2 counter-opponent argument; I checked it against `counter_prediction` and `one_step_gap` [verified: lean_Task1b2 l.61–125, 127–201].
  - (ii) A prefix-checking program that turns "point mass at every reachable history" into a 𝒞_O selector.
- Both are written out in §2 W4. I also extend Wyeth's diagonal to m actions as a class-level witness, kept separate from the claim about π\*.

### Objection 5 (novelty): CONCEDED

- Π_O = RandEst_O is Wyeth Thm 9 plus the converse for measures [verified: l.560–578].
- Code-dependent completion is stated at l.522–526.
- Exact ties produced by the oracle are discussed at l.1162–1169.
- Nachbar's uniform best response is already defined at reachable histories [verified: lit01 l.63, 78].
- Candidate contributions (ii) and (iii) are withdrawn, and (i) is narrowed. See §3.

---

# Revised analysis

## 0. Verdict table

**Fixed objects:**
- α > 0 is a common lower bound on the best-reply payoff against G.counterMove(a), over all a [verified: `finite_game_floors`, used at lean_Task1b2 l.218, 233–236].
- δ\* := min(α/(1+α), δ₀(G)), where δ₀ is H5-A's small-discount threshold if H5-A is stated for δ < δ₀.
- The witness uses any rational δ ∈ (0, δ\*).

| | Verdict | Conf. | One line |
|---|---|---|---|
| W1 | HOLDS | 95% | 𝒞_O = functions computed with almost-surely constant output by a probabilistic O-machine. C1, C2, C3 and C5 hold; there is no C4. |
| W2 | HOLDS, with the (b′) prior | 92% | The raw-wrapper embedding fails for some O (now fully sourced). The completed-wrapper prefix prior gives exact equality with ratio 2^{-\|wrap c\|} for every typed step oracle. |
| W3 | HOLDS for every rational δ ∈ (0,1) | 85% | Wyeth Thm 18 applied to the encoded predictive environment, which is O-estimable, plus contraction. Optimality holds at every legal history with E > 0. |
| W4 | HOLDS | 90% | Π_O = RandEst_O = O-samplers. π\* ∉ DetEst is proved **directly** for δ < α/(1+α). π\* genuinely randomizes at a reachable tie. |
| W5 | DetEst is the only break | 85% | Unconditional for the policy-side failure. The route through B1 still waits on H5-A. |

## 1. Definitions

- **Oracle O.** A typed, n-ary step reflective oracle over the alphabet types {opponent move Fin n, action Fin m, binary} [verified: wyeth App. C "Types for symbols" l.1783–1802]. Queries are fresh independent samples [verified: wyeth l.483–487]. q(T, x) is the completion, and O randomizes only at p = q_α [verified: l.470–498].
- **C(T).** The sampler that binary-searches q(T, ·) using O. It halts almost surely and λ_{C(T)}(·|x) = q(T, x) [verified: Wyeth Thm 9 l.560–573].
- **𝒞_O.** As in the first draft: f ∈ 𝒞_O iff some O-machine outputs enc(f a) with probability 1 on every a.
- **RandEst_O.** Almost-surely halting estimators whose every output is within 2^{-k} of the target.
- **DetEst.** The special case of RandEst_O where the estimator lies in 𝒞_O.
- **Π_O.** Almost-surely halting O-samplers. Π_O = RandEst_O [verified: Wyeth Thm 9 and l.575–578].
- **Prior ξ^O.** Unchanged from the first draft.
  - Codes: base k ↦ the k-th probabilistic O-machine; malformed descriptions decode to a fixed divergent machine.
  - Wrappers: wrap c ++ p ↦ C(mach p)∘N∘M_c.
  - Kernels: kernel(p)(h) := q(mach p, enc h), always a measure.
  - Weights: 2^{-|p|} on Valid codes, total mass exactly 1 (Obj. 2).
  - The uniform-opponent machine is a base code, so E(h) ≥ w_unif·n^{-|h|} > 0 on legal histories.

## 2. Proofs

### W1
C1: query-free machines. C2 and C3: sequential runs, intersecting two probability-1 events. C5: induction on k with finitely many probability-1 stages [inference]. The sources list only C1, C2, C3 and C5 [verified: BATCH5 §1 l.15–23].

### W2

**Lemma A.** If T halts almost surely on x, then q(T, x) = λ_T(·|x) [verified: wyeth l.488–494].

**Lemma B.** λ_{T∘M}(b|x) = Σ_u Pr[M(x) = u]·λ_T(b|u), because oracle calls are fresh samples [inference].

**Exact self-dominance.** Fix c computing f ∈ 𝒞_O and set emb(p) = wrap(c) ++ p. This is injective, and the weight ratio is exactly 2^{-|wrap c|} [verified: analogous to `prior_wrap` l.317–339]. The composite C(mach p)∘N∘M_c halts almost surely. Applying Lemma A, then Lemma B, then Thm 9:

kernel(emb p)(h) = q(mach p, N(f(enc h))) = wrapKernel f (kernel p)(h)

This holds for **every** valid p, including codes whose inner wrappers are defective [inference].

**CoversPure.** A move ∈ 𝒞_O has an almost-surely constant base machine. By Lemma A its kernel is δ_move, with positive weight [inference].

**Counterexample.** The raw-wrapper embedding T ↦ T∘M_f fails for an O extending O′ on {T_∅, T′} (Obj. 1) [verified: App. C l.1803–1816 + inference].

**Note on the naive LTF prior** (the referee's open question). In a plain prior over pTMs, the map T ↦ code(C(T)∘N∘M_c) is again an embedding with exact kernel equality, by Lemmas A and B and Thm 9. It has a uniform ratio whenever the machine encoding makes that code equal to header_c ++ code(T). (b′) is this construction with the encoding made explicit. So the naive prior is self-dominating under such an encoding, just not via raw wrappers [inference].

### W3
- **Environment.** Use the referee's encoding: on legal histories, ν(b, r | h, a) = p(b|h)·[r = payoff(a, b)], with a computable fallback elsewhere.
- **p(b|h) is O-estimable.**
  - Each kernel factor is estimable by Wyeth Thm 8 [verified: l.528–542].
  - E is estimable by length-L truncation with the exact omitted mass (Obj. 2).
  - E(h) > 0, so the ratio is estimable.
- **Discount.** For rational δ ∈ (0,1), γ_t = δ^{t−1} and Γ_t = δ^{t−1}/(1−δ) are estimable, so Wyeth Thm 18 gives an O-computable greedy tournament policy π\* [verified: l.768–836].
- **History-wise optimality.**
  - π\* is supported on argmax Q\*(h, ·) at every legal h [verified: l.760–763, 830–833].
  - Bellman contraction with factor δ and rewards in [0,1] give V^{π\*} = V\* ≥ V^ρ at every legal h with E(h) > 0.
  - The normalized Lean value equals the encoded-environment value: prove it by induction on horizon N, with tail error ≤ δ^N [inference; matches `forced_value` l.1235–1276].
- **Conclusion.** BRClosed(Π_O, ξ^O) holds.

### W4

**Membership.**
- Constant policies and 𝒞_O-pure policies lie in Π_O.
- Π_O is closed under forceAction: test equality with a fixed encoded history.
- DetEst ⊆ RandEst_O = Π_O [inference / verified Thm 9].

**(i) π\* ∉ DetEst, directly, for δ < α/(1+α).**
1. Suppose π\* were DetEst. A rational threshold test on the deterministic estimates gives a selector s ∈ 𝒞_O with π\*(h)(s(h)) > 0 everywhere, via C1, C2, C3 and C5 [inference; cf. `exists_pure_selector`, Core_Computability l.145–200].
2. Let move := counterMove∘s ∈ 𝒞_O. CoversPure gives a component of weight w > 0 with kernel δ_move.
3. Along the path where the agent follows s and the opponent plays move:
   - every history has positive π\*-mass;
   - the evidence E_t is non-increasing and ≥ w;
   - so p_t := E_{t+1}/E_t → 1 [verified: the same structure as `counter_prediction` l.80–125].
4. payoff(s(h), counterMove(s(h))) = 0 [verified: `counter_zero` l.164]. The best reply r earns ≥ α. Hence

   Q\*(h, r) − Q\*(h, s(h)) ≥ (1−δ)(p_t·α − (1−p_t)) − δ,

   which tends to (1−δ)α − δ > 0.
5. So at a late path history, s(h) is strictly suboptimal yet has positive mass. This contradicts the support property from W3 [inference].

This step does not use H5-A.

**(ii) π\* genuinely randomizes at a reachable history.**
1. Suppose π\*'s sampler were a point mass at every reachable legal history.
2. Define a selector program: on a legal input h, run the sampler on each proper prefix in turn, and output a fixed fallback at the first mismatch with the recorded action. If every prefix matches, run the sampler on h. Illegal inputs get the same fallback.
3. Matching prefixes stay reachable, so the sampler is only ever run where it is a point mass. The output is therefore almost surely constant: the program is in 𝒞_O.
4. It agrees with π\* on reachable histories, which is all that (i) used. So (i) rules it out [inference].
5. Hence π\* is not a point mass at some reachable, positive-evidence h. Its support is contained in argmax Q\*(h, ·), so **at least two actions tie exactly at h**, and the oracle's randomness at the tie point is what produces the randomization.

The tie history is found by contradiction, not constructed (G6).

**(iii) Class-level witness.** Wyeth's diagonal policy, extended to m actions:
- query each action at threshold ½;
- play an action different from the one identified, with a fixed fallback.

This policy is in Π_O and disagrees with each 𝒞_O selector at that selector's assigned history length [verified: wyeth l.1147–1151 + inference]. This is a separate claim from (i) and (ii).

## 3. W5 verdict and novelty

**Verdict.** The witness is: any typed step reflective oracle O, 𝒞_O, the (b′) prior ξ^O, Π_O = RandEst_O, and a rational δ ∈ (0, δ\*). For this witness:
- the prior-side hypotheses hold at full strength (exact kernel equality, uniform constant);
- every policy-side hypothesis holds except DetEst;
- BRClosed holds history-wise.

¬DetEst for the optimal policy and the reachable tie are proved directly. The break point is "estimator output almost surely correct, but not almost surely constant." [inference]

The degenerate-witness caveat stands: Π = all policies makes BRClosed trivial [verified: `exists_exact_bayes_optimal`]. So the H5-B2 row should fix Π_O = RandEst_O.

**Not new:**
- the Purity diagnosis and the diagonal [Wyeth §8];
- code-dependent completion [l.522–526];
- Π_O = RandEst_O [Thm 9];
- tournament optimality [Thm 18];
- ties forced by the oracle [l.1162–1169];
- reachable-history uniform best response [Nachbar, lit01 l.78].

**Remaining claimed contributions** ([미확인], i.e. not yet checked against the literature):
- (1) An exact prior-index self-embedding with a uniform weight ratio over a reflective-oracle class. This includes the observation that raw wrappers fail and completed wrappers work.
- (2) Applying it to the repository's DetEst, normalized history-wise value and arbitrary RewardableZeroCounterGame, including the direct small-δ proof of ¬DetEst. That proof transplants our own Task1b2 argument, so it is new relative to Wyeth's setting, not to our repository.

The discount-independent ε belongs to H5-A, not to B2.

## 4. Remaining gaps, most severe first

1. **G2 (medium-high).** There is no formal model of probabilistic O-machines yet: fresh calls, Lemma B, the RandEst calculus, and the prefix-check selector.
2. **G4 (medium).** The Lean identification of `normalizedValue` with the encoded-environment Bellman value is sketched, not formalized.
3. **G1 (medium, downgraded).** The B1 route (H5-A for a general ClosedClass) is still pending in Lean. B2's own ¬DetEst no longer depends on it.
4. **G5 (low).** Bookkeeping:
   - N implements encode∘decodeHistory;
   - typed alphabets;
   - malformed codes decode to a divergent default;
   - S = 1 is a paper proof (Lean has only ≤ 1).
5. **G6 (low).** The tie history is non-constructive.
6. **G7 (low).** The witness covers only rational δ < δ\*. Larger rational δ give BRClosed, but the direct ¬DetEst argument does not cover them; that would need H5-A. δ = 0 needs the separate myopic tournament.
7. **G8 (open, not required).** Whether 𝒞_O ≠ Computable for a given O.
8. **G3: CLOSED** by Wyeth App. C l.1803–1816.
