<!-- B_revised · claude_code · 2026-12-10 22:53 -->

# H5-B2 Round 2: author's response to the referee and revised analysis

**Summary of the outcome.** I accept the referee's main objection. ∃O ∀δ ∈ [0,1) is **refuted** for every game in scope, so the open Lemma K is no longer needed. Fixed decision 2 then marks H5 `PARTIAL`. Of the five minor points, three are incorporated as wording fixes and two are agreements that need no change. I concede the R2.6 point as worded and adopt the referee's text repair.

## Response to the referee

### Objection 1 (FATAL, R1): CONCEDED. The verdict changes from "OPEN" to "REFUTED"

I concede four specific errors.

- **(a) The "equivalence" overreached.** My Baire reduction (R1-a) proves only the forward implication: ∃O∀δ ⇒ some π ∈ Π_O is interval-optimal. My §3 wrote "⇔", which is unproved. [inference] I retract it.
- **(b) The "equivalent form" of Lemma K was false.** I said that analyticity failing on every interval was equivalent to a dense set of kinks. The referee's counterexample refutes this. Let q_j be an enumeration of distinct rationals in (0,1) and take Σ_j 2^{-j}(x−q_j)_+². This function is convex and C¹, so it has no kinks. But its second derivative jumps at every q_j, so it is analytic on no interval. [inference: the check is immediate] I retract it.
- **(c) My failed diagonal was the wrong one.** I tested signs of the rest of the mixture through threshold queries, and the oracle can absorb those at ties. The referee's opponent ν never makes such a test. It *samples* π directly from π's own code and reacts only to the learner's **past** actions. Nothing is left for the oracle to resolve at a tie. [inference]
- **(d) The root-value route was unnecessary.** I had already derived in R1-b(2) that for a *fixed* π the tie Q^π_δ(h,a) = Q^π_δ(h,a′) is an identity between two power series. The referee's step is to drop the interval altogether. Every δ ∈ D_π is a zero of the single analytic function F = W_{h,a} − W_{h,a′}, which does not depend on δ. Once F ≢ 0 is shown, D_π is discrete. [inference]

**I re-checked the referee's proof step by step and accept it.**

1. **ν is covered with its exact law.** ν is an almost-surely halting stochastic O-sampler on every encoded history, because π ∈ Π_O halts almost surely and the remaining logic is finite. The base indices C_B(M_k) preserve every law of mass one. So some base index has weight w > 0 and kernel exactly ν. This needs more than pure coverage, and the dictionary supplies it. [verified: r1_A_revised l.28 (base sampler C_B(M_k) for *every* code) and l.42 ("The output law is exactly the input law"), l.48]
2. **The game constants exist.**
   - The stage value satisfies v ≤ stageCap, and every row has a cell ≥ stageCap + rewardGap. So R > v exists. [verified: lean_FiniteGames l.119–125]
   - A rational matrix game has a rational minimax column q_−. [inference: LP over ℚ]
   - g > 0 holds by `counter_best_pos`, and payoff(a, counterMove a) = 0 holds by `counter_zero`. [verified: l.115, l.117]
3. **Merging.** We have P_ξ(h) ≥ w·P_ν(h), with the same learner factor on both sides. This gives KL ≤ log(1/w) on every prefix. Together with the chain rule and Pinsker, E_ν[e_t] → 0 over K-round windows. Dividing by p_a gives the bound conditional on the first action. [inference: standard]
4. **The block comparison.**
   - On branch a, optimality of π at each block-start history beats "play r_+, then maximin". That gives ≥ (1−d)(R − e/p_a) + dv − d^L.
   - On branch a′, the opponent plays q_− throughout, so any learner gets ≤ v + e/p_{a′}.
   - Identical series force these fixed-offset block sums to be equal. With d^L < ½(1−d)(R−v), two actions cannot both keep mass ≥ ε as e → 0. [inference]
5. **The contradiction at cycle starts.**
   - The stage reward against counterMove(ã), with ã ~ π independent, is at most 1 − Σ_a π(a|h)². This tends to 0, so the value is at most d^N + o(1). [inference]
   - Forcing a best response to the counter-column of the most likely row gets at least (1−d)·g·max_a π(a|h) − o(1).
   - These clash because d^N < ½(1−d)g. The case d = 0 is included. [inference]
6. **Independence of δ.** ν was built using one d ∈ D_π (through N and L), but F does not depend on d. Reachability and positive evidence do not depend on δ. [verified: lean_FiniteGames l.135–145] Supports of π do not depend on δ either. So F(δ) = 0 for every δ ∈ D_π. That is because forcing a supported action is an admissible comparator, so all supported Q^π-values equal V^π. [inference]

The refutation does not depend on the referee's exact characterization of Δ(Π_O). I give that characterization separately, at lower confidence (§1.4).

### Objection 2 (R2.1): CONCEDED, wording refined

I adopt the referee's additions. For a *partial* program, the nested bisection intervals contain the completion cutoff rather than a "true p". Zero-mass nodes of the raw bit program may diverge, but the completed bit sampler still halts almost surely. [verified: r1_A_revised l.42] PASS stands.

### Objection 3 (R2.2): CONCEDED

I add the referee's memoization counterexample. A preprocessor can re-query a randomized tie until it sees 1. Its output is still fixed, but the child's law changes. Fresh, independent flips are adopted as the model semantics. [verified: wyeth l.483–487, l.1732–1743 (cited by referee); ltf l.157–169]

### Objection 4 (R2.3): no change needed

We agree: a selector that works on the relevant histories suffices, so the "every history" remark was unnecessary. [verified: r1_A_revised l.83–91]

### Objection 5 (R2.4): CONCEDED (indexing)

I use Wyeth's indexing γ_t = δ^{t−1} and Γ_t = δ^{t−1}/(1−δ). My δ^t/(1−δ) was off by one; this is harmless after normalization, but now fixed. [verified: r1_A_revised l.69]

### Objection 6 (R2.5): no change needed

We agree. The referee adds that, by Objection 1, the tie is in fact **sensitive to the discount**. I add this as a strengthening in §2.5.

### Objection 7 (R2.6): CONCEDED as worded

The repair is to put the DetEst quantifiers explicitly into the Π-table: DetEst for the tested policy and for the comparator. [verified: CRITERIA l.6, l.50] Both readings leave the refuted all-δ requirement in place, so this is no longer what decides B2.

---

# Revised analysis

## 0. Verdict table

| Item | Verdict | Conf. | One line |
|---|---|---|---|
| **R1: ∃O ∀δ ∈ [0,1)** | **REFUTED**, for every O and every RewardableZeroCounterGame | 85% | For each π ∈ Π_O, D_π lies inside the zero set of a nonzero analytic function. So for every O, Δ(Π_O) is countable. |
| Strongest true form | ∀ countable S ⊆ [0,1) ∃O ∀δ ∈ S. Plus: no O works on any uncountable set. | 80% | Comeager and positive-measure sets of discounts are therefore impossible. |
| Exact scope for a fixed O | Δ(Π_O) = the reals in [0,1) that have a deterministic-output O-name | 70% | Not needed for the refutation. |
| R2.1 Lemma A / C_B | PASS | 90% | |
| R2.2 Lemma B | PASS, with fresh flips as the model assumption | 88% | |
| R2.3 All-δ ¬DetEst | PASS | 88% | |
| R2.4 normalizedValue = Wyeth's normalized value | PASS; the zero-evidence and δ = 0 conventions must be written out | 88% | |
| R2.5 Prefix-scan selector | PASS, strengthened to a δ-sensitive tie | 85% | |
| R2.6 Policy-side hypotheses | GAP in the literal Π-table; text repair stated | 85% | |
| **B2 under decision 2** | **Not satisfiable, so H5 = `PARTIAL`** | 85% | [verified: CRITERIA l.12] |

## 1. R1

### 1.1 Setup (unchanged)

- D_π := {δ ∈ [0,1) : π is exactly optimal at every h with 0 < historyMass ∧ 0 < evidence}, and Δ(Π) := ⋃_{π∈Π} D_π. [verified: BATCH5 l.27 for BRClosed; the union form is inference]
- Reachability does not depend on δ. [verified: lean_FiniteGames l.135–145]
- V^ρ_δ(h) = (1−δ) Σ_j r_j^ρ(h) δ^j with r_j ∈ [0,1]. This is analytic on (−1,1). [inference from l.159–181]

### 1.2 Lemma T: some tie at a reachable history is not an identity

**Lemma T.** Fix O, G and π ∈ Π_O with D_π ≠ ∅. Then there are a reachable positive-evidence history h and actions a ≠ a′ in supp π(h) such that F := W_{h,a} − W_{h,a′} ≢ 0. Here W_{h,a}(z) = Σ_j z^j 𝔼^π_ξ[r_{t+j} | h, A_t = a].

*Proof.* This is the referee's construction, which I re-checked in steps 1–6 of the response above. [inference]

### 1.3 Theorem R1 (refutation)

For every O, m, n and G:

1. Each D_π is a subset of F_π^{-1}(0) ∩ [0,1), which is discrete in [0,1) and hence countable. [inference: by Lemma T and the tie argument in step 6]
2. Π_O is countable, so Δ(Π_O) is countable. [inference]

**Corollary.** ¬∃O ∀δ ∈ [0,1) BRClosed(Π_O, ξ^O, G, δ). This holds for every G, so it does not matter whether B2 is read as ∀G or ∃G. Indeed, no O works on any uncountable set of δ. That excludes comeager sets and sets of positive measure. A stronger oracle only changes *which* countable set is available. [inference]

My earlier Baire reduction (R1-a) is now superseded, though it is still valid as a necessary condition. Lemma K is withdrawn: it is no longer needed and was misformulated.

### 1.4 Positive forms

**(P1) Lower inclusion.** If δ has a deterministic-output O-name, then δ ∈ Δ(Π_O), via the certified tournament. [verified: r1_A_revised l.65–71; extension to O-names is inference, 80%]

**(P2) Any countable set.** Every countable S ⊆ [0,1) can be covered by a single O. Assign δ_k as the completion cutoff of a reserved oracle-free looping machine on input k. Reflectivity on subsets extends this to a global oracle, and querying the cutoffs yields names for P1. [verified: r1_A_revised l.73; wyeth App. C l.1803–1816 as cited; the simultaneous version is inference, 80%] The case ∀δ ∃O is the special case S = {δ}.

**(P3) Upper inclusion (70%).** The referee's isolating-interval certificate works as follows. F is O-estimable with certified bounds and a derivative bound on compact subintervals of (−1,1). Hardcode a rational interval in which δ is the only zero. For a dyadic cut, a certificate that F is bounded away from 0 exists exactly on the half without the zero, and every certificate found is correct. So the side of δ is decided deterministically, and δ gets a deterministic-output O-name. [inference] This also handles zeros of even multiplicity, because the test is |F| > 0, not a sign change.

### 1.5 Escape routes

All of these are closed. [verified: l.110 (ℚ payoffs), l.130 (percept)]

- A policy cannot read δ, since `Policy` is History → PMF.
- δ cannot be carried inside G: payoffs are rational, and the percept is ⟨b, payoff⟩.
- A δ-indexed class Π^δ is just ∀δ∃ in disguise.
- A stronger O leaves Π_O countable.
- The last candidate was a single policy optimal on an interval. Theorem R1 refutes it, since D_π is discrete.

## 2. R2

### 2.1 Lemma A / C_B: PASS

[inference; verified: r1_A_revised l.42]
- Closed-interval bisection keeps the completion cutoff, including when a query lands exactly on it.
- An independent uniform U₀ differs from the cutoff almost surely, so the procedure halts.
- Tree rejection at positive-mass nodes uses fresh trials. Zero-mass nodes are reached with probability 0, and the completed bit sampler still halts almost surely there.

### 2.2 Lemma B: PASS

Fresh, independent flips on each call are an explicit model assumption, and they match Wyeth's `flip(O(T,x,p))` semantics. Under memoization the composition can fail: a preprocessor with fixed output can still alter the child's law. [verified: wyeth l.483–487; inference]

### 2.3 All-δ ¬DetEst: PASS

[inference; verified: r1_A_revised l.83–91, lean_FiniteGames l.115–117]
- Supported actions are Q*-maximal, so the refinement σ is optimal along its path. The gap is at most δ^N.
- E_t decreases to E_∞ ≥ w_c > 0. Hence V^σ(h_t) ≤ 1 − E_{t+N}/E_t + δ^N, which tends to δ^N.
- The forced comparator gets at least (1−δ)g·E_{t+1}/E_t, which tends to (1−δ)g. Contradiction.
- SelfDom is not used.

### 2.4 normalizedValue: PASS

[inference; verified: l.154–181; r1_A_revised l.69]
- With γ_t = δ^{t−1} and Γ_t = δ^{t−1}/(1−δ), we get weights (1−δ)δ^j and a tail ≤ δ^N.
- At zero evidence, nextMass = 0, so predictReal = 0. Such branches carry no probability.
- δ = 0 uses the one-step objective at each history.

### 2.5 Prefix-scan selector: PASS, strengthened

The scan argument stands. [verified: r1_A_revised l.93] Lemma T strengthens it: every best response π ∈ Π_O at any δ ∈ Δ(Π_O) has a reachable positive-evidence history h with supported a ≠ a′. There, Q^π_δ(h,a) = Q^π_δ(h,a′), yet the two continuation series differ. So the exact tie that forces randomization holds only at δ and at no nearby discount. [inference]

### 2.6 Policy-side hypotheses: GAP, text repair stated

- Formal H5-A has exactly one failure: DetEst of π*. The comparators are 𝒞_O-pure or forced policies, which are DetEst and belong to Π_O. [verified: BATCH5 l.15–31; r1_A_revised l.77]
- The literal Π-table at CRITERIA l.50 ("Purity + 근사기가 𝒞에 듦", i.e. Purity plus "approximators lie in 𝒞") would count two failures. That would violate the rule at CRITERIA l.63 (§3.3, "Purity만 빠질 것", i.e. only Purity may fail).
- **Repair:** rewrite the table with the DetEst quantifiers from the correction at CRITERIA l.6. This is a user decision about the criteria text. It does not rescue B2 (§3).

## 3. Consequence for H5-B2

**Decision-2 B2 is false, so per CRITERIA l.12 the refutation is recorded and H5 = `PARTIAL`.** [verified: CRITERIA l.12; inference for the application]

**What can be recorded as proved:**
- Theorem R1 and Lemma T: for every O, at most countably many discounts admit a best response in Π_O, and each such best response has a tie that holds only at its own discount.
- P1 and P2: one oracle covers any prescribed countable set of discounts, including all computable δ.
- W1–W4, which survive red-team round 2.

**Suggested status line:** "임의 메커니즘은 Purity(DetEst)를 깨야 함(증명). 반사 오라클은 임의의 가산 δ-집합에서 증인을 줌(증명). 모든 실수 δ를 동시에 덮는 단일 오라클은 존재하지 않음(증명)." (In English: any mechanism must break Purity (DetEst), proved; reflective oracles give a witness on any countable set of δ, proved; no single oracle covers all real δ at once, proved.) [inference]

**Open for the user:** whether to amend decision 2 to "∃O ∀δ ∈ S for any prescribed countable S", or to ∀δ∃O. This is a criteria decision. I do not relitigate it here.

## 4. Remaining gaps, by severity

1. **(Moderate) Lemma T is a paper proof checked once by me.** The steps I would have a second referee re-verify:
   - transferring block rewards from ν to ξ conditional on a supported first action (the factor 1/p_a);
   - that the K-round window covers both the block and the first N rounds.

   [inference]
2. **(Moderate) P3 (upper inclusion)** has only been sketched: O-estimability of F, uniformly on compacts, with a derivative bound. It is not needed for the refutation.
3. **(Minor) P2** relies on Wyeth App. C "reflectivity on subsets" for countably many prescribed cutoffs at once. That was checked through r1 citations, not re-read here.
4. **(Definitional) The R2.6 criteria-text repair.**
5. **(Model) Fresh-flip semantics** must be stated in any write-up.

Novelty of Theorem R1 and Lemma T: **[미확인]** (not yet checked against the literature).
