# Red-team review of novelty: branch A, "no computable policy is ε̄-optimal with ε̄ independent of δ, under a semimeasure program prior, in antagonistic 2×2 games"

Date: 2026-12-03. Reviewer stance: try to kill the claim.

Tags:
- **[verified-full-text]**: I read the statement and proof myself in the primary PDF during this session.
- **[verified-project]**: verified from full text by an earlier project session (project notes 01/03/06). I did not re-read it.
- **[secondary]**: known only through another paper's restatement.
- **[unverified]**
- **[analysis]**: my own mathematical reasoning. It is not checked by any source.

Project context I read (local):
- `GrainOfTruth/research/STATUS.md`
- `literature/03_분류표_매핑과_간극.md` (gap claim §3.1–3.2)
- `literature/06_Nachbar_출판본_CS검증_로그.md`
- Lean sources:
  - `Games/ProgramOpponentPrior.lean`
  - `Games/SimultaneousSemimeasure.lean`
  - `Games/Antagonistic2x2.lean`
  - Mathlib `Computability/PartrecCode.lean`

Facts about the formal setting that matter below [verified by reading the Lean code]:
- **Value.** The value is the *recursive* (Bellman) value: `predictReal = nextMass/evidence`, which sums to ≤ 1. The deficit means termination, which gives reward 0 and no continuation. This is Leike's "recursive value function" W (thesis Def. 4.10), unnormalized by (1−δ).
- **Optimality notion.** The notion is *uniform* optimality via a one-step `forceAt` deviation. It is checked at every history with `policy.historyMass h * evidence h > 0`. For a deterministic π this means "π's own action path, with any opponent moves that have positive evidence". It is the same notion as Nachbar's "uniform ε optimization (reachable histories)". It is **not** Leike–Hutter's "all histories".
- **What 001 actually gives.** The 001/005 condition `ε + ε/((1/4)(1−δ)) < gap` is on the *unnormalized* value. So it gives unnormalized ε ≈ gap·(1−δ)/5, which is **normalized ε ≈ gap·(1−δ)²/5**.
- **The prior is not a Solomonoff prior.** The weights are 2^{-1-n}, where n = `Encodable.encode code`. Mathlib's `encodeCode` uses `Nat.pair`, which is quadratic, for `pair/comp/prec`. For example, `comp cf cg => 2*(2*Nat.pair (encodeCode cf) (encodeCode cg)+1)+4`. So a program's weight is roughly doubly-exponentially small in its bit length. This prior has a grain of truth on every computable opponent, but it lacks the invariance ("O(1) overhead") property of universal priors. Consequence [analysis]: the lowest-index program consistent with a history always has posterior share ≥ 1/2 among the consistent programs, because Σ_{m>n} 2^{-1-m} = 2^{-1-n}.

---

## Q1. Is the claim already proved, or immediately implied by known results?

### Takeaway
Not literally. But almost every ingredient is already in the literature, and some of it is stronger than what the project has proved:
1. Nachbar 2005 (WP) already gets a **δ-independent normalized ε̄ = m₁ − M₁ for pure strategies** under measure beliefs. Its randomized extension loses exactly a factor 1/(1−δ). That loss is the project's "ε ∝ (1−δ)" phenomenon, and Nachbar's randomized bound is still one factor of (1−δ) *better* than 001.
2. Leike–Hutter (UAI 2015, and thesis Thm 6.17) already prove a **discount-agnostic, policy-uniform ε = 1/9 impossibility of computable ε-optimal policies** in the semimeasure/recursive-value setting with termination = reward 0. The proof needs no merging at all, only a reduction from the halting problem. It does this for a *specially chosen* universal mixture.

What is not covered:
- the canonical fixed prior, which Leike–Hutter explicitly could not handle ("for arbitrary universal mixtures … only … incomputability");
- randomized policies with δ-independence under learning-based (twin) arguments;
- the 2×2-game embedding with deterministic partial-program opponents.

### Cited Findings
- **Nachbar 2005 WP, value is unnormalized [verified-full-text].** It defines continuation payoff as "Vi(σh) = E(Σ_{n≥1} δ^{n−1} ui(zn))", which is unnormalized. Uniform ε best response (Def. 1) holds "for any h that is reachable under (σ*₁, σ^{β₂})": V₁(σ*₁h, σ^{β₂}h) + ε ≥ max V₁(σ₁, σ^{β₂}h). — [Nachbar 2003 ISER DP 597](https://www.iser.osaka-u.ac.jp/static/resources/docs/dp/2003/DP0597.pdf)
- **Nachbar 2005 WP, Lemma 3(2) [verified-full-text].** "Suppose that MM holds. Then there is an ε′ > 0 such that, for any δ ∈ [0,1), any ε ∈ [0,ε′), and any pure strategy s1 ∈ S1, if s2 ∈ S^M_2(s1) then s2 is an ε evil twin of s1." The appendix proof chooses ε′ with "ε < (1/(1−δ))[m1 − M1]". It argues that the player "expects to earn at most ((1−δ^ℓ)/(1−δ))[(1−λ)M1 + λū1] + δ^ℓ ū1/(1−δ)", whereas "any best response must expect to earn at least m1, on average, following any history". So in **normalized** units the bound is ε̄ = m₁ − M₁, independent of δ, for pure strategies. — [same source, Appendix pp.22–23](https://www.iser.osaka-u.ac.jp/static/resources/docs/dp/2003/DP0597.pdf)
- **No merging rate is needed [verified-full-text].** The same proof uses only that the set N_ℓ(η,z) of good prediction times is "not empty", i.e. has density 1, for every η and ℓ. So the prior weight of the twin (the project's "obstacle 2") never enters the bound. — [same source](https://www.iser.osaka-u.ac.jp/static/resources/docs/dp/2003/DP0597.pdf)
- **Nachbar 2005 WP, Lemma 5 (purification) [verified-full-text].** "if σ1 is a uniform ε best response … then s1 is uniformly ε/((1−δ)ξ) optimal". The proof of Theorem 3 concludes "σ1 cannot be a uniform ε best response for ε less than ε′(1−δ)ξ". For randomized strategies the guaranteed normalized ε is therefore (1−δ)·ξ·(m₁−M₁). — [same source, p.19](https://www.iser.osaka-u.ac.jp/static/resources/docs/dp/2003/DP0597.pdf)
- **Nachbar 2005 WP, Theorem 1(2) [verified-full-text].** "If MM holds then, for any δ ∈ [0,1), if Σ̂ is learnable and satisfies CS and symmetric then Σ̂ is not consistent." Consistency is defined as "for any ε > 0" (Def. 5). So the theorem as stated is qualitative per δ, and any δ-uniformity lives only in the lemmas. The published Econometrica version is [unverified]: the project could not access it. — [same source](https://www.iser.osaka-u.ac.jp/static/resources/docs/dp/2003/DP0597.pdf)
- **Nachbar 1997 [verified-project].** Prop. 4 and Prop. 5 have the form "There is a δ̄ … and an ε̄>0 such that, for any rational δ∈[0,δ̄), any ε∈[0,ε̄) …" for Turing-implementable strategies. Remark 7 says the extension to patient players is "not known … although it does extend for some nongeneric stage games, such as Matching Pennies", with no proof. — project file `06_Nachbar_출판본_CS검증_로그.md`, from the [JSTOR copy](http://www.dklevine.com/archive/refs4576.pdf)
- **Leike–Hutter 2015, Theorem 14 [verified-full-text].** "AIXI_LT and AIXI_DC are not computable for any universal Turing machine U." The proof builds an adversarial μ that gives reward 0 while the agent follows π*ξ and reward 1 forever after a deviation. It uses on-policy convergence V*ξ(æ<t) → 0 and then linearity: "V^π_ξ(æ<t) ≥ w_μ μ(..)/ξ(..) V^π_μ(æ<t) ≥ w_μ". Values are normalized by 1/Γ_t (Def. 4). So the contradiction margin is w_μ, which depends on the policy and **not on the discount**. — [arXiv:1510.05572](https://arxiv.org/pdf/1510.05572)
- **Leike–Hutter 2015, Theorems 17 and 18 [verified-full-text].** "There is a universal Turing machine U′ and an ε > 0 such that any ε-optimal policy for AIXI_LT is Σ⁰₁-hard", with the Π⁰₂-hard analogue for AIXI_DC. The construction is ξ′ := ½ν + ⅛ξ, where ν mimics ξ until the observations read 1^{n−1}0. After that, "Taking the action α next gives rewards 1/2 forever. Taking the action β next gives rewards 1 forever if n ∈ A, otherwise the environment ν ends". The proof derives |V*(hβ) − V*(hα)| > 1/9 and picks "ε := 1/9". Definition 10 makes ε-optimal mean V*ν(h) − V^πν(h) < ε for **all** histories. — [arXiv:1510.05572](https://arxiv.org/pdf/1510.05572)
- **Leike–Hutter 2015, scope of the lower bounds [verified-full-text].** "For arbitrary universal mixtures, we prove the following weaker statement that only guarantees incomputability" (Thm 14). The Discussion says: "we proved weaker lower bounds for AIXI independent of the universal Turing machine (Theorem 14) and for ε-optimal AIXI for specific choices of the universal Turing machine (Theorem 17 and Theorem 18)". — [arXiv:1510.05572](https://arxiv.org/pdf/1510.05572)
- **Leike thesis 2016, Theorem 6.17 [verified-full-text].** Thm 6.17 is "Some ε-optimal AIXI are Σ⁰₁-hard", under the standing assumption "Γ_t > 0 for all t". The recursive value is Def. 4.10, "V^{π,m}_ν(æ<t) := (1/Γ_t) E[Σ γ_k r_k | æ<t]", and is bounded in [0,1]. The thesis notes: "Theorem 6.15 … is agnostic towards the underlying universal Turing machine. The latter [6.17] talks about ε-optimal policies and gives a stronger hardness result, at the cost of depending on one particular universal Turing machine." — [arXiv:1611.08944](https://arxiv.org/pdf/1611.08944)
- **Leike thesis 2016, Theorem 5.13 [verified-full-text].** "Computable Policies are Dense": computable policies come arbitrarily close in Legg–Hutter intelligence. The reason given is "by memorizing what AIXI would do for the first k steps". So *ex-ante* ε-optimality at the empty history is achievable computably for each fixed discount. — [arXiv:1611.08944](https://arxiv.org/pdf/1611.08944)
- **Dogmatic prior [verified-project].** Leike–Hutter COLT 2015, Thm 7: for any computable π, universal ξ and ε>0 there is a universal ξ′ such that π(h) is the unique ξ′-optimal action on all π-consistent h with V^π_ξ(h) > ε. — project file `01_문헌별_정리.md` §6, [arXiv:1510.04931](https://arxiv.org/abs/1510.04931)
- **Wyeth et al. 2025 [verified-project].** Works only with reflective oracles, and the oracle-free computable class is not in its future work. Forward citations on Semantic Scholar list 2602.23242 "A Model-Free Universal AI"; citations of LTF16 include 2611.14454 "Solomonoff Induction with Reflective Oracles", which is also oracle-based. No paper among the forward citations addresses the oracle-free game case. — [arXiv:2508.16245](https://arxiv.org/abs/2508.16245); [arXiv:2611.14454](https://arxiv.org/abs/2611.14454); [Semantic Scholar API citations](https://api.semanticscholar.org/graph/v1/paper/arXiv:2508.16245/citations)
- **Embedded Universal Predictive Intelligence (Meulemans et al., 2025/26).** A multi-agent AIXI extension. Its abstract states no oracle-free impossibility result. I read only the abstract. — [arXiv:2511.22226](https://arxiv.org/abs/2511.22226)

### Inferences
- **[analysis] Implication chain 1: normalized prior + deterministic policies.** This is the project's 010 setting restricted to deterministic π. It is essentially Nachbar 2005 Lemma 3(2) + Lemma 4.
  1. Computable deterministic π. The evil twin `counter∘choose` is computable, so the prior covers it (`programOpponentPrior_covers`). This is Nachbar's CS step.
  2. Weak learning along the twin path is given by 009 or by the Solomonoff deterministic-sequence bound. Under a normalized predictive this is Nachbar's learnability.
  3. Under a measure belief, mixing 50/50 (in general, the mixed maxmin) guarantees normalized value ≥ m₁. For antagonistic 2×2 games, m₁ ≥ gap/2. This is exactly what 010 proves.
  4. Along the path, the ℓ-step predictions are accurate (on N_ℓ), so π's normalized value is ≤ (1−λ)(1−δ^ℓ)M₁ + λ + δ^ℓ with M₁ = 0. Choose ℓ ≫ 1/(1−δ) and then η small.
  5. Conclusion: for every δ, ε̄ = gap/2 − o(1), uniform in π.

  If 010 is assembled with 009 for **pure** policies under a normalized prior, the result is a corollary of Nachbar's 2003/2005 proof, not a new theorem.
- **Side check on the game class [analysis].** In the Lean `Antagonistic2x2Game` class, counter_zero + deviation_gain force `counterMove` to be a bijection. If c(a) = c(!a) = b, then u(!a,b) = u(!a,c(!a)) = 0 < gap, a contradiction. So pure maxmin M₁ = 0 < gap/2 ≤ m₁, which means Nachbar's MM holds for the whole class.
- **[analysis] 001 is weaker than the literature.** Nachbar's randomized bound is unnormalized ε < (m₁−M₁)·ξ, i.e. normalized (1−δ)(m₁−M₁)ξ. 001 gives normalized ≈ gap(1−δ)²/5. 001 loses an extra (1−δ) because it compares only a *single* one-step deviation; Nachbar compares a whole ℓ-step continuation. The project should not present 001 as an advance on Nachbar in any respect except the semimeasure framing.
- **[analysis] Implication chain 2: semimeasure, recursive value, deterministic π, π-dependent ε.** Adapt LH Thm 14. Let twin_dev = counter(choose(h)) while the agent follows π; after the agent's first deviation it plays the constant c(a₀) forever, so the agent's best response earns ≥ gap per round.
  1. On π's path, V^π_ξ(h_t) → 0 in normalized terms. This holds deterministically along the path, because both π and twin_dev are deterministic and the ℓ-step on-path predictions converge.
  2. Recursive values are linear in the mixture, so the deviating policy has V_ξ(h_t) ≥ (w_twin/ξ(h_t))·gap ≥ w_twin·gap.
  3. So π is not (w_twin·gap/2)-optimal, for every δ.

  This is a near-verbatim transplant of LH Thm 14/6.15. It gives δ-independence but **π-dependence**.
- **[analysis] Implication chain 3: semimeasure, planted prior, all computable (even randomized) π, ε̄ uniform and δ-independent.** Transplant LH Thm 17 / thesis 6.17 into the game using deterministic partial opponents. At trigger histories h_n, whose opponent moves encode n, the planted component behaves as follows.
  - After action α, half of it plays a constant move forever (agent value ≈ 1) and half terminates immediately (value 0). So V(α) ≈ 1/2.
  - After action β, it plays a constant move iff ∃k S(n,k), and otherwise diverges, which means immediate termination.

  The termination = 0 semantics makes these values exactly 1/2, 1 or 0 in normalized units, with no horizon effects. So the margin is a fixed constant for **all δ**. For randomized π, take ε small enough (≈ margin/3) that the ε-optimal action must get probability > 1/2. Since π's probabilities are computable, approximating them would decide A. So the "semimeasure, oracle-free, δ-independent ε̄" phenomenon is **already essentially proved** in the single-agent literature for planted priors, and it needs *neither* evil twins *nor* merging. The project's "unexplored gap" claim (03 §3.1) is overstated. What remains open is the fixed-prior version (see Q3, T3).
- **[analysis] Uniform vs. all-history.** LH's ε-optimality is over all histories, whereas the project's is over reachable histories. Chain 3 survives the restriction, because the trigger histories carry π's own actions and opponent moves with positive ξ-evidence, so they are reachable for every π.

### Gaps
- The exact published statements of Nachbar 2005 Theorem 1, Lemma 3 and Lemma 5 (Econometrica 73(2)) are not verified; only the 2003 WP is. In particular, whether ε′ in Lemma 3(2) is stated as δ-independent.
- I did not find a paper that does chain 3 in a *game* with fixed payoff matrices. My search was arXiv/Semantic Scholar forward citations of LTF16 and Wyeth 2025, and web search.
- Foster–Young 2001 remains [secondary] (project notes only). It concerns payoff perturbation and does not address computable priors.

---

## Q2. Is the claim plausibly FALSE? Where is δ-independence decided?

### Takeaway
"Obstacle 2" (the merging bound depends on the twin's weight w(π)) is **a red herring** for *uniform* optimality. Uniform optimality lets you pick an arbitrarily deep reachable history, so no rate is needed: Nachbar's and Leike–Hutter's proofs use none.

δ-independence is decided by two other things:
- **(a) Randomization.** Purifying a randomized policy costs 1/(1−δ) (Nachbar Lemma 5).
- **(b) Off-path semimeasure deficit ("obstacle 1").** Under termination = 0, the minmax guarantee "a best response expects ≥ m₁ on average" fails. A π-dependent *hell-twin* (counter π on path, diverge after any deviation) can make deviation look worthless.

A dogmatic-prior construction shows that the claim is false if the prior may depend on π. So any proof must use specific features of the fixed prior. I rate the target as plausible but unproven. A twin-only proof route looks unlikely to give a π-uniform ε̄ under the semimeasure semantics. A halting-reduction route (chain 3) is the most promising, but on the canonical index-geometric prior it faces a posterior-share problem.

### Cited Findings
- **Purification loses 1/(1−δ) [verified-full-text].** Lemma 5 gives "ε/((1−δ)ξ)". — [Nachbar 2003 WP](https://www.iser.osaka-u.ac.jp/static/resources/docs/dp/2003/DP0597.pdf)
- **Nachbar's MM argument uses a measure-only fact [verified-full-text].** "any best response must expect to earn at least m1, on average, following any history given positive probability". — [Nachbar 2003 WP, p.23](https://www.iser.osaka-u.ac.jp/static/resources/docs/dp/2003/DP0597.pdf)
- **Semimeasure vs. measure [verified-full-text].** LH15 note: "If the environment ν ∈ M is a measure … then we get computable ε-optimal policies" (Cor. 13, via effective-horizon truncation). The incomputability for semimeasures comes from termination, not ties: "Just like V conditions on surviving forever, so does M eliminate the weight of programs that do not produce infinite strings." — [arXiv:1510.05572](https://arxiv.org/pdf/1510.05572)
- **Dogmatic prior uses a "hell" environment [verified-project].** Thm 7: deviating from π sends the agent to "hell" (reward 0), while observations are generated as by ξ, so the posterior weight never decreases on π-consistent histories. — project file 01 §6, [arXiv:1510.04931](https://arxiv.org/abs/1510.04931)
- **Mathlib encoding [verified, local source].** `encodeCode (comp cf cg) = 2*(2*Nat.pair (encodeCode cf) (encodeCode cg)+1)+4`, and `Nat.pair` is quadratic. So the code-index prior 2^{-1-n} is not invariant up to multiplicative constants under program composition. — [Mathlib PartrecCode.lean (local copy)](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Computability/PartrecCode.lean)

### Inferences
- **[analysis] Why obstacle 2 is spurious.** The target asks: does there exist a reachable h with V*(h) − V^π(h) > ε̄/(1−δ)? For a deterministic twin, predictions along the twin path converge *deterministically*: Σ_t (1 − ξ(o_t|h_t)) ≤ ln(1/w) for computable sequences, and 009 gives the analogous count of bad rounds. Then, for every δ, there are infinitely many t at which the next ℓ(δ) predictions are all ≥ 1−η. We only need one such t, so w affects *where* the bad history lies, not how bad it is. The ε bound comes from the *value comparison* at that history, not from the merging rate.
- **[analysis] Where δ-dependence really enters, item 1: one-step vs. sustained deviation.** 001's `forceAt` compares a single forced action followed by π. The immediate gain is ≤ 1 unnormalized, so this route can only ever give unnormalized ε = O(1). After the telescoping loss of 1/(1−δ) it gives the (1−δ)² normalized bound seen in 001. A normalized δ-independent ε̄ needs the comparison policy to deviate for Θ(1/(1−δ)) rounds. So it needs subjective beliefs about *off-path* opponent behaviour.
- **[analysis] Where δ-dependence really enters, item 2: off-path survival under the semimeasure.** On the twin path the posterior converges to the class C of programs agreeing with the twin on the *whole* path. Off-path, the members of C can be anything, including "hell-twins" that diverge right after a deviation. Under recursive value with termination = 0, deviating to a 50/50 mix earns only (1/2)·(discounted survival after the deviation). The only programs in C guaranteed to reward deviation are those like twin_dev, with share ≥ w(twin_dev). That gives chain 2's ε(π) = w·gap, which is not uniform in π. Under a *normalized* predictive, survival is 1 by definition and Nachbar's m₁ argument goes through. That is exactly why 010 needs `hnorm`. The Opus review of 010 correctly flagged that `hnorm` "removes all semimeasure deficit".
- **[analysis] The dogmatic/hell counter-construction (kills the prior-agnostic version).** Fix a computable deterministic π and ε′>0. Define ξ′ = (1−ε′)·ξ_hell + ε′·ξ, where ξ_hell(o|h) = ξ(o|h) on π-consistent histories and terminates otherwise. The opponent kernels are still l.s.c., and ξ′ still has a grain of truth on every computable opponent.
  - On π-reachable histories, posterior shares stay at (1−ε′) : ε′.
  - Any π′ ≠ π agrees with π until it deviates. It then collects at most one round of reward under ξ_hell before termination.
  - Hence (1−δ)(V*_{ξ′} − V^π_{ξ′}) ≤ (1−δ) + ε′ at every reachable h, for every δ.

  So for this prior, π is uniformly (ε′ + (1−δ))-optimal in normalized terms. **For the target statement with the prior fixed first this is not a counterexample.** But it shows:
  - (i) ε̄ must depend on the prior, and inf over grain-of-truth semimeasure priors of ε̄ is 0;
  - (ii) any proof must exploit something about the specific prior beyond "grain of truth + l.s.c. + semimeasure";
  - (iii) for that prior, as δ→1 the "uniform" deviation gain is entirely carried by the ε′ "honest" part.
- **[analysis] Plausibility of FALSE for the canonical code-index prior.** For a refutation one needs, for each ε̄, some δ and a computable π that is ε̄-optimal at *all* reachable histories. Two obstructions:
  - (a) At π's own twin path, the minimal-index member of C carries posterior share ≥ 1/2. If that member is a hell-twin, deviation is worth ≤ 1/2 + o(1) rather than ≈ gap. That does not suffice for refutation. π would need all but an ε̄-fraction of C to be hell-like, which the index-geometric prior makes implausible. Wrapping a program in a "detect off-path, then loop or play constant" shell increases the index only polynomially, but the weight drops by a factor 2^{-(poly(n)−n)}. So both hell-variants and honest variants are expensive, and whichever has the smaller index dominates. That is encoding-dependent rather than controllable by π.
  - (b) More importantly, π must also be near-Bayes-optimal at the *other* reachable histories, where the posterior is dominated by programs whose behaviour encodes halting information. LH Thm 17/18 show that such histories force Σ⁰₁/Π⁰₂ hardness whenever one planted component has posterior share > ~1/2. On the index-geometric prior, the minimal-index consistent program has share ≥ 1/2 automatically, which is suggestive but not quite enough: one needs share > 1/2 + margin, or a symmetric "reference" component as in LH's ½ν + ⅛ξ.

  My estimate: the target is more likely true than false (subjective ≈ 60–70%). It is unlikely to be proved by the twin + merging route the project planned. The likely route is a halting-problem reduction at trigger histories, whose difficulty is posterior-share control under the fixed prior.
- **[analysis] On-path vs. uniform vs. ex-ante.**
  - Ex-ante (empty-history) ε-optimality is achievable computably for each fixed δ (LH thesis Thm 5.13, the memorization argument). So an ex-ante variant of the target is FALSE for fixed δ. Whether a *single* computable π is ex-ante ε-optimal for all δ simultaneously is a separate, unclear question.
  - For deterministic π, "uniform over reachable histories" equals "on π's action path, with all opponent replies". The twin argument and LH chain 3 both live there, so no strengthening to all-histories is needed.
- **[analysis] Subjective vs. objective.** All statements are subjective: values are under the agent's own ξ. The objective version is 006 ("deterministic true opponent"), already marked COROLLARY. With the evil twin as the true opponent, objective regret ≈ (1 − P(!choose)) per round, which is a different and easier question.

### Gaps
- I could not settle whether, under the canonical index prior, some reachable history exists where a fixed planted halting-gadget program has posterior share strictly above 1/2 for infinitely many n. This is the crux of T3 below.
- It is unknown whether the 1/(1−δ) loss in Nachbar's Lemma 5 is tight, i.e. whether there are randomized strategies and measure beliefs with uniform ε(δ)→0 normalized. I found no source.

---

## Q3. Which variants would be genuinely novel and publishable? Ranking

### Takeaway
Ranked by novelty × plausibility × Lean-formalizability:
1. **T4**: game-embedding of LH Thm 6.17 with an explicit planted computable-weight semimeasure prior. Quick and honest, but low–moderate novelty.
2. **T3**: halting-hardness for the *canonical/every* grain-of-truth prior. Highest novelty; it is the open "all-UTM" analogue that LH left. Uncertain.
3. **T2**: δ-independent ε̄ for *randomized* policies under normalized beliefs, which would sharpen Nachbar's Lemma 5. Moderate novelty and moderate plausibility.
4. **T1**: π-dependent, δ-independent bound for deterministic π under the semimeasure prior. Very plausible and easily formalized, but corollary-level.

The target as currently phrased is a mixture of T1–T3. It should be split, and its novelty claim tied to T3 or T2 only.

### Cited Findings
- LH explicitly limit ε-optimal hardness to "specific choices of the universal Turing machine" and give only exact-AIXI incomputability for arbitrary UTMs. — [arXiv:1510.05572](https://arxiv.org/pdf/1510.05572); [thesis arXiv:1611.08944](https://arxiv.org/pdf/1611.08944)
- Nachbar's randomized extension is stated with loss "ε′(1−δ)ξ". — [Nachbar 2003 WP](https://www.iser.osaka-u.ac.jp/static/resources/docs/dp/2003/DP0597.pdf)
- Nachbar 1997 Remark 7: extension to patient players "not known … although it does extend for … Matching Pennies" (no proof given). — [verified-project], [JSTOR copy](http://www.dklevine.com/archive/refs4576.pdf)

### Inferences
Candidate statements, all [analysis]:

**T4. Planted prior, game version of LH Thm 6.17.** For every antagonistic 2×2 game G there is an explicit l.s.c. semimeasure prior ξ_G. It has computable weights, mixes deterministic partial-program opponents, and has a grain of truth for every computable opponent. There is also ε̄ = c·gap, with c ≈ 1/24, such that for every δ ∈ [0,1) no computable, possibly randomized, policy is uniformly ε̄-optimal in normalized terms at π-reachable histories. The proof reduces from the halting problem; it needs no twins and no merging.
- Novelty: low–moderate (a transplant of LH 2015 into games; the randomized-policy extension is new but small).
- Plausibility: ~95%.
- Lean: high. Mathlib has the halting problem and `Nat.Partrec.Code`; no Blackwell–Dubins is needed. The project's semimeasure machinery already fits.
- Publishable as a short ALT/UAI note only if combined with T3-type material; alone, a workshop or arXiv note.

**T3. Every grain-of-truth prior of program type / canonical prior, uniform ε̄ via hardness.** For the fixed prior Σ_n 2^{-1-n}[code n] (or, more ambitiously, for every computable-weight prior over all partial-recursive opponents) there is ε̄ > 0 such that every uniformly ε̄-optimal policy, for any δ, computes ∅′. Hence none is computable.
- Novelty: high. It is the multi-agent analogue of the open "ε-optimal AIXI incomputable for every UTM" question that LH 2015 explicitly sidestepped. Answering even the single-agent version would interest COLT/ALT.
- Plausibility: ~50%. The dogmatic construction shows that the quantifier order "prior, then ε̄" is essential and that ε̄ must depend on the prior. For the index-geometric prior, the "minimal consistent index has share ≥ 1/2" lemma is a promising lever.
- Lean: moderate (a hardness reduction plus posterior-share accounting).
- A *negative* answer would also be novel: some computable policy is ε-optimal for some universal prior and every ε, in the uniform sense.

**T2. Randomized policies, δ-independent, normalized belief (measure).** Take MM 2×2 games, a measure belief with a grain of truth on all computable behaviour strategies, and *randomized* computable π. Then ε̄ = c·(m₁−M₁)·ξ_purity for all δ. This removes Nachbar's 1/(1−δ) loss. Alternatively, prove the loss is tight; that would refute the randomized part of the target.
- Novelty: moderate. It is a quantitative sharpening of an Econometrica theorem and connects to Nachbar 1997 Remark 7.
- Plausibility: ~55%. Strong merging (Blackwell–Dubins) on π-typical paths is uniform in δ for π's *own* value, but bounding V* needs off-policy predictions. That is fine where π has full support and problematic where it is nearly deterministic, so a case split is needed.
- Lean: low–moderate. It needs Blackwell–Dubins or KL-merging machinery that is not in Mathlib.

**T1. Deterministic π, canonical semimeasure prior, ε(π) independent of δ.** For every computable deterministic π, no δ makes it uniformly (w(twin_dev)·gap/2)-optimal in normalized terms.
- Novelty: low (LH Thm 14 adapted).
- Plausibility: ~98%.
- Lean: high. It needs multi-step on-path convergence, which extends 009, plus linearity of recursive value in the mixture.
- Good as an internal milestone; not publishable alone.

**Additional honest reframing.** "001 + 009 + 010 assembled" for deterministic π under a *normalized* prior is a corollary of Nachbar 2005 Lemma 3(2). It should be cited as such and not claimed as new.

### Gaps
- No source tells whether the "all-UTM ε-optimal AIXI incomputability" (the single-agent T3) was solved after 2016. Forward-citation checks found nothing, but that is absence of evidence, not proof. A targeted search of ALT/COLT 2017–2026 and of Hutter–Quarel–Catt, *An Introduction to Universal Artificial Intelligence* (2024 book) is recommended.

---

## Q4. Is a Lean/Mathlib formalization of a known result itself publishable (ITP/CPP)? What is the bar?

### Takeaway
Yes. ITP and CPP routinely publish formalizations of known mathematics. They judge design choices, library contributions and lessons learned rather than mathematical novelty. Mathlib's `Nat.Partrec.Code`, which the project uses, itself came from an ITP 2019 paper formalizing *known* computability theory. A small corollary (e.g. 001 alone) is below the bar. A coherent library would plausibly clear CPP/ITP, especially if the paper discusses the formalization difficulties. Such a library would cover:
- semimeasure mixtures with recursive value;
- Solomonoff/merging bounds;
- LH Thm 14 / 6.17-style incomputability;
- Nachbar's evil-twin theorem.

The difficulties include `ENNReal`/`toReal` value functions, termination semantics, and `Encodable` priors that are not universal.

### Cited Findings
- Carneiro, "Formalizing computability theory via partial recursive functions", ITP 2019 (LIPIcs 141, 12:1–12:17). It formalizes known results ("construction of a universal partial recursive function and a proof of the undecidability of the halting problem") as mathlib extensions. — [Dagstuhl LIPIcs ITP 2019](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2019.12); [arXiv:1810.08380](https://arxiv.org/abs/1810.08380)
- The CPP 2026 call lists "certified mathematical libraries and mathematical theorems". It asks submissions to "Thoroughly discuss the theory or design choices underpinning the formalization", to "Compare the design choices to those made in other libraries", and to "Draw conclusions that can guide future formalization efforts". — [CPP 2026 at POPL'26](https://popl26.sigplan.org/home/CPP-2026)
- A web search found no existing Lean formalization of AIXI or Solomonoff induction. This is weak evidence of absence: one search only. — [search result: Wyeth, Formalizing Embeddedness Failures (math, not proof assistant)](https://arxiv.org/html/2505.17882v1)

### Inferences
- **[analysis] What a credible CPP/ITP paper would need.**
  - (i) A reusable library: chronological semimeasures, mixtures, posterior, recursive value, linearity, the dominance/merging bound, and on-policy value convergence.
  - (ii) At least one "headline" known theorem fully formalized, e.g. LH Thm 14 (No AIXI is computable) and/or Nachbar's MM evil-twin theorem with exact constants.
  - (iii) A frank discussion of modelling choices: termination = 0 versus normalized measures, and reachable-history uniformity.
  - (iv) A note on the non-universality of the `encodeCode` index prior and its consequences. This is a genuine "formalization pitfall" finding: invariance-up-to-constants fails, and the minimal-index program has share ≥ 1/2.

  If the formalization exposes an imprecision in the literature, that strengthens the paper. Candidate imprecisions: Nachbar's Lemma 3(2) quantifier order ("there is ε′ … for any δ" while the proof fixes δ first), and the 1/(1−δ) loss in Lemma 5.
- **[analysis] Calibration.** The current 001–010 Lean files (~3k lines) are probably too thin and too corollary-like for a CPP main-track paper. With T1 + T4 + a Nachbar-Lemma-3 formalization they could be a reasonable CPP/ITP submission, or a Lean Together / workshop paper as a fallback. Mathematical venues (COLT/ALT/Econometrica theory) require T2 or T3.

### Gaps
- No direct precedent was found for a CPP/ITP paper formalizing Bayesian game theory or AIXI incomputability. Acceptance odds are therefore my judgment, not evidence-based.
- The published Econometrica 2005 text could not be checked, so the quantifier issue in Lemma 3(2) may have been fixed in print.
