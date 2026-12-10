<!-- B_analysis · claude_code · 2026-12-10 22:36 -->

# H5-B2 Round 2: independent analysis

## 0. Verdict table

| Item | Verdict | Conf. | One line |
|---|---|---|---|
| **R1 (∃O ∀δ∈[0,1))** | **OPEN, reduced to a single lemma.** It is refuted if Lemma K holds (I believe it does, about 75%). | 85% on the reduction, ~75% on K | Π_O is countable for every O, and each policy's set of good discounts D_π is closed. So by Baire's theorem, ∃O∀δ forces one policy in Π_O to be exactly optimal for a whole interval of δ. That in turn forces δ ↦ V*_δ(∅) to be real-analytic on that interval. Lemma K says this never happens for ξ^O. |
| Strongest proved positive form | ∃O ∀δ that are O-computable (a countable dense set), and ∀δ ∃O with O reflective relative to δ | 80% | Not B2 under fixed decision 2 |
| R2.1 Lemma A / C_B | **PASS** | 90% | Closed-interval bisection keeps q even when a query hits q exactly. Tree rejection never visits mass-0 prefixes. |
| R2.2 Lemma B | **PASS, with a stated model assumption** | 85% | Needs fresh, independent flips per call. This matches Wyeth's semantics, and is needed even when the preprocessor's output is deterministic. |
| R2.3 A's all-δ ¬DetEst | **PASS** | 88% | The Bellman step holds via an N-step unrolling with tail ≤ δ^N. E_t decreases to a positive limit. |
| R2.4 normalizedValue = Wyeth Γ_t-value | **PASS (minor GAP: the toReal convention)** | 85% | δ=0 needs the separate myopic treatment, because Wyeth's Γ_t is 0 there. |
| R2.5 Prefix-scan selector ∈ 𝒞_O | **PASS** | 85% | Every internal sample is taken at a reachable positive-evidence history, where π* is a point mass. |
| R2.6 Policy-side hypotheses | **GAP (definitional)** | 80% | Formal H5-A (DetEst) has exactly one failure. The criteria's Π-form lists "근사기가 𝒞에 듦" (approximators in 𝒞) separately from Purity, so read literally, two listed assumptions fail. |

---

## 1. R1: ∃O ∀δ ∈ [0,1)

### 1.1 Setup

Fix m, n, G, a prior P, and a policy π. Define

D_π := {δ ∈ [0,1) : ∀h, (0 < π.historyMass h ∧ 0 < G.evidence P h) → ∀ρ, V^ρ_δ(h) ≤ V^π_δ(h)},

where V is `normalizedValue`. Then BRClosed(Π,P,G,δ) ⇔ δ ∈ ⋃_{π∈Π} D_π, and the set of good discounts is Δ(Π) := ⋃_{π∈Π} D_π. [verified: BATCH5 §1 l.27, the definition of BRClosed; the union form is inference]

Two facts used throughout:

- **Reachability does not depend on δ.** Neither π.historyMass nor G.evidence P mentions δ. [verified: lean_FiniteGames l.135–145, `historyMass` and `evidence` have no discount argument]
- **Values are power series in δ.** For fixed ρ and h, `finiteValue` at depth k is Σ_{j<k} δ^j r_j^ρ(h), where r_j ∈ [0,1] is the expected stage payoff at offset j. Payoffs are nonnegative and δ ≥ 0, so the ⨆ over k is a monotone limit. Hence V^ρ_δ(h) = (1−δ) Σ_j r_j^ρ(h) δ^j. [verified: definitions at l.159–181; the series form is inference] Two consequences [inference]:
  - The derivative is bounded by 2/(1−β)² on [0,β], uniformly in ρ, so the family is equi-Lipschitz there.
  - Each V^ρ_·(h) is real-analytic on (−1,1).

### 1.2 Theorem R1-a (reduction): proved, holds for every prior and every countable Π

**(i) Each D_π is relatively closed in [0,1).** D_π is an intersection over h and ρ of the sets {δ : V^ρ_δ(h) − V^π_δ(h) ≤ 0}. Each such set is closed because the difference is continuous in δ. [inference]

**(ii) Δ(Π) is F_σ.** If Π is countable and Δ(Π) = [0,1), then some π ∈ Π and some α < β satisfy [α,β] ⊆ D_π. [inference] Proof: [0,1) is completely metrizable, hence a Baire space. A countable union of closed sets that equals the space has a member with nonempty interior.

**(iii) Π_O is countable for every O.** Each member is the law of some O-machine code, and there are countably many codes. [inference]

**Corollary.** ∃O ∀δ∈[0,1) BRClosed(Π_O, ξ^O, G, δ) implies: ∃O ∃π∈Π_O ∃α<β such that π is exactly optimal under ξ^O at all its reachable positive-evidence histories, for every δ ∈ [α,β]. Call this **interval-optimality**. [inference]

The point is that oracle strength cannot help. Whatever O is, Π_O stays countable and the policy cannot see δ. The only remaining question is decision-theoretic: does ξ^O admit an interval-optimal policy?

### 1.3 Theorem R1-b (consequences of interval-optimality): proved

Let π be interval-optimal on I = [α,β]. Two things follow.

**(1) The root value is analytic on I.** The empty history has historyMass 1 and evidence Σ_i w_i > 0, so the root is reachable under every policy. [inference from the base case 1 of `reverseRecOn` at l.137] Define the unnormalized optimal root value

W*(δ) := sup_ρ Σ_j r_j^ρ(∅) δ^j.

- W* is convex on [0,1). Each term is a power series with nonnegative coefficients, hence convex, and a supremum of convex functions is convex.
- On I, W* = Σ_j r_j^π(∅) δ^j, which is real-analytic.
- So W* has no kink (no point where its left and right derivatives differ) in I. [inference]

**(2) Ties become identities.** Take a reachable h and two actions a, a' in supp π(h). Exact optimality gives Q^π_δ(h,a) = Q^π_δ(h,a') = V*_δ(h) for every δ ∈ I. To see this, note V^π = Σ_a π(a|h) Q^π(h,a) and Q^π ≤ Q* ≤ V*, so equality at V* forces equality term by term. Both sides are analytic on (−1,1) and agree on an interval, so by the identity theorem they agree coefficient by coefficient. The tie therefore holds for every δ ∈ (−1,1), including δ = 0. [inference]

**Why the hint "disjoint optimal action sets" does not work at the root alone.** For each action a, the set {δ : a ∈ A*_δ(∅)} is closed, and finitely many such sets cover [0,1). By Baire, some action is root-optimal on a subinterval. So action sets at a single history cannot refute anything; the obstruction has to come from values, which (1) captures. [inference]

### 1.4 Lemma K and the conditional refutation

**Lemma K (open).** For every binary reflective oracle O and every RewardableZeroCounterGame G, the function δ ↦ W*_O(δ) := sup_ρ (1−δ)^{-1} V^ρ_δ(∅) under ξ^O is real-analytic on no open subinterval of [0,1). Since W*_O is convex, an equivalent form is: its kink set is dense.

**Theorem R1-c (conditional).** Assume K, or K for a single G when B2 is read as ∀G. Then for every O:

- each D_π (π ∈ Π_O) is closed with empty interior, so it is nowhere dense;
- Δ(Π_O) is therefore meager.

In particular ∃O∀δ is **false**. So is the weaker "∃O ∀δ in a comeager set". [inference from R1-a and R1-b]

**Status of K.** It is not proved.

- **Evidence for it.** ξ^O contains, with positive weight, deterministic computable environments that reward patience at every rational exchange rate: "lose x now to gain y L rounds later". In finite MDPs, interval-optimal (Blackwell) policies do exist. That is exactly why any refutation must use the richness of ξ^O.
- **What blocks a proof.** Each such environment's effect enters a mixture whose other parts cannot be controlled.
- **What does not work.** I tried diagonal environments E_θ that simulate π via O and choose their reaction by testing the sign of the rest of the mixture's coefficient. This fails. The reflective oracle can resolve every threshold test at an exact tie, putting all the E_θ in a consistent fixed point where the total is ≡ 0. That is exactly the mechanism by which reflective oracles absorb diagonalization. [verified: wyeth2025 l.488–494, "allowed to randomize when p = q_α exactly … avoids diagonalization"; the failure of my construction is inference]

So R1 is **OPEN**. The reduction is proved, and it pins the whole question on the analyticity of one convex function.

### 1.5 Strongest proved positive forms

**(P1) ∃O ∀δ ∈ [0,1) with δ O-computable.** This covers all computable δ, a countable dense set. Round-1 W3 already handles computable δ [verified: r1_A_revised l.69–71]. The tournament machine only needs certified approximations of δ, which a deterministic-output O-machine supplies. [inference]

**(P2) ∀δ ∃O, with O reflective relative to the binary expansion of δ.** Then δ is O-computable and P1 applies.

Neither form is B2 under fixed decision 2. [verified: H5_COMPLETION_CRITERIA l.12]

### 1.6 Escape routes

- **Policies reading δ.** Not possible: `Policy` is History → PMF Action.
- **Putting δ into G.** Not possible:
  - payoffs are ℚ, so G cannot carry an irrational δ [verified: l.110];
  - the percept is ⟨b, payoff⟩ [verified: l.130];
  - adding δ to the percept changes the History type and the theorem, which is a cheat.
- **A δ-indexed class Π^δ.** This is ∀δ∃Π in disguise.
- **A stronger oracle answering δ-dependent comparisons.** Useless, because Π_O stays countable (R1-a(iii)).
- **A single δ-independent policy that is optimal on an interval.** This is the only remaining route, and it is exactly ¬K.

---

## 2. R2

### 2.1 Lemma A and C_B: PASS

**Reflective oracle conditions.** For a.s.-halting T with P(T outputs 1) = p, a query at threshold q behaves as follows:

- q < p: the answer is 1;
- q > p: the answer is 0, because P(output 0) = 1 − p > 1 − q;
- q = p: the answer is arbitrary. [verified: wyeth l.479–494]

**Bisection keeps p.** Use closed intervals: an answer of 1 sets lo := q, an answer of 0 sets hi := q. Either answer at q = p keeps p ∈ [lo, hi]. The widths halve, so the limit point is exactly p.

**The output has the right law.** Compare an independent uniform U₀ against the intervals. The procedure halts once U₀ lies outside, which happens a.s. because U₀ ≠ p a.s. The output is 1 with probability exactly P(U₀ < p) = p.

**Tree rejection.** At a node with positive mass, the raw rejection loop halts a.s. and has the correct conditional. Bit totalization then preserves that law. A child of mass 0 is chosen with probability 0, so it is never visited. [inference; the arithmetic checks]

Residual point: the C_B output must itself be an a.s.-halting O-machine, so that it can serve as a child inside wrappers. It is, because every step either halts or makes progress in the bisection. [inference]

### 2.2 Lemma B: PASS, as an explicit model assumption

Wyeth states that "calling O(T,x,p) is equivalent to invoking flip(O(T,x,p))", which is a fresh draw on each call. [verified: wyeth l.483–487] LTF says only that oracles "randomly return 0 or 1", which is consistent but less explicit. [verified: ltf l.161]

The assumption is genuinely needed, even though the preprocessor M_c outputs f(x) a.s. Under a memoizing semantics (the same query gets the same answer within a run), the child T's queries could coincide with queries M made. T's conditional law given M's transcript would then differ from λ_T(·|f(x)). **Repair:** state "fresh independent flip per call" as the adopted semantics, citing Wyeth l.483–487. The reflectivity conditions are defined under the same semantics, so this is consistent. [inference]

### 2.3 A's all-δ ¬DetEst argument: PASS

**Bellman step.** Take any reachable positive-evidence h. From V^{π*}(h) = Σ_a π*(a|h) Q^{π*}(h,a) and Q^{π*} ≤ Q* ≤ V*, exact optimality forces supp π*(h) ⊆ argmax Q*(h,·). Since s(h) ∈ supp π*(h), the policy σ is greedy with respect to Q* along its path. Unrolling N steps:

V*(h) − V^σ(h) = δ^N · E_σ[V*(h_N) − V^σ(h_N)] ≤ δ^N → 0.

Zero-evidence children carry weight 0. For δ = 0 the claim is the one-step statement. [inference]

σ reaches only histories that π* also reaches. The reason is that s has π*-mass at least 1/(2m) at every history, not only at reachable ones. [verified: lean_Core_Computability `exists_pure_selector` l.145–200, cited]

**Limit step.**

- The covered component's likelihood is 1 along its own path, so E_t ≥ w_c > 0. E_t is decreasing, so it converges to a positive limit E_∞, and E_{t+N}/E_t → 1 for fixed N.
- σ is deterministic, so the probability of staying on the zero path for the next N rounds is exactly E_{t+N}/E_t. The off-path loss is at most 1 − E_{t+N}/E_t, and the tail is at most δ^N.
- The comparator gets at least (1−δ)·g·E_{t+1}/E_t, which tends to (1−δ)g > 0. [verified: `counter_best_pos` at l.117; the rest is inference]

The counter-opponent is in 𝒞_O (C2 applied to s and the finite table `counterMove`), and ξ^O covers it via a base kernel that is exactly a point mass (Lemma A). [inference]

### 2.4 normalizedValue = Wyeth's Γ_t-normalized value: PASS, with a minor GAP

With γ_k = δ^k and Γ_t = δ^t/(1−δ), Wyeth's value is (1−δ) Σ_j δ^j r_{t+j}, which matches l.178–181.

- **Finite-depth approximation.** Finite expectimax to depth N leaves a normalized tail of at most δ^N.
- **δ = 0.** Here Γ_t = 0 for t ≥ 1, so Wyeth's normalization is undefined. The myopic tournament over Σ_b q(b|h)·u(a,b) is optimal at every history and handles this case. [inference]
- **Minor GAP.** At zero-evidence children, `predictReal` evaluates (x/0).toReal. This is 0 because nextMass ≤ evidence forces x = 0, but this should be stated. It is harmless, since those children have weight 0. [verified: l.154–157]

### 2.5 Prefix-scan selector ∈ 𝒞_O: PASS

Suppose π* is a point mass at every reachable positive-evidence history. The scan works as follows:

- Every prefix examined before the first mismatch is π*-reachable (mass 1) and has positive evidence, since every consistent history does under CoversPure. So each sample there is a.s. the unique action.
- A mismatch is therefore detected a.s. at a fixed position, after which the scan outputs a default.
- Payoff consistency is decidable from the ℚ payoff table.

The output is a.s. fixed on every input, so s ∈ 𝒞_O. This contradicts 2.3. Hence π* has support of size at least 2 at some reachable history. By the Bellman step in 2.3, all actions in that support have exactly equal Q*. [inference]

### 2.6 Policy-side hypotheses: GAP (definitional)

**Formal H5-A (DetEst).**

- The comparators that A's argument builds (σ forced at h_t) are 𝒞_O-pure or forced. They have exact rational estimators, so they are DetEst. [inference]
- Exactly one assumption fails: DetEst of π*. [verified: BATCH5 l.8, l.23, l.31]

**Criteria Π-form.** The criteria list four policy-side conditions [verified: CRITERIA l.50]:

- `Purity`
- closure under `forceAction`
- 𝒞-pure policies are included
- "근사기가 𝒞에 듦" (the approximators are in 𝒞)

If the last condition is read as applying to every π ∈ Π, then Π_O = RandEst_O fails it as well as Purity. That is two failures, which violates §3.3 ("Purity만 빠질 것", only Purity may fail).

**Repair.** Adopt the BATCH5 reading: the single assumption is DetEst (which implies Purity via `exists_pure_selector`), and "approximators in 𝒞" applies only to the comparators. That repair is a criteria-text decision for the user. Under the repaired reading, both readings check out.

---

## 3. Consequence for H5-B2 under the fixed decisions

**PARTIAL; B2 cannot be closed on paper now.**

- Items W1–W4 survive the red-team (R2.1–R2.5 pass). R2.6 needs a one-line criteria fix.
- Decision 2 demands ∃O∀δ. By R1-a, that is equivalent in strength to the existence of a policy in Π_O that is interval-optimal for ξ^O.
- That is neither proved nor refuted (Lemma K). I estimate about 75% that it is false.
- If K is proved, the criteria (l.12) say to record the refutation and mark H5 `PARTIAL`.

So under decision 2, B2 is very likely not closable at all. The recordable result is:

> R1-a + R1-b (proved): ∃O∀δ ⇔ "some single O-computable policy is exactly optimal for ξ^O on an interval of discounts", which forces δ ↦ W*_O(δ) to be analytic on that interval.
> P1 / P2 (proved): the positive forms that do hold.

## 4. Gaps, ranked by severity

1. **(Blocking) Lemma K is unproved.** Proving it refutes ∃O∀δ, and also the comeager version. Disproving it requires exhibiting an interval-optimal reflective policy. The candidate tool, diagonal environments, fails because of tie absorption (§1.4).
2. **(Definitional) R2.6:** the criteria wording "Purity + approximators in 𝒞" versus DetEst. This needs a user decision.
3. **(Model) R2.2:** the fresh-flip semantics must be stated explicitly, citing Wyeth l.483–487. LTF is less explicit.
4. **(Minor) P1 for non-computable O-computable δ** rests on the round-1 W3 argument with δ supplied by an O-machine. That step was not independently re-derived here.
5. **(Minor) R2.4:** the toReal / 0-evidence convention and the δ = 0 case must be written out.
6. **(Scope)** It is unspecified whether B2 requires BRClosed for every G or for some G. R1-c needs K only for one G if B2 is read as ∀G, and for every G otherwise.

Novelty of R1-a/b: [미확인] (literature not checked).
