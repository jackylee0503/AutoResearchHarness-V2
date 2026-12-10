<!-- A_analysis · codex · 2026-12-10 22:36 -->

## 0. Verdict table

| Item | Verdict | Confidence | Finding |
|---|---|---:|---|
| R1 | **REFUTED** for the game-general witness | 98% | [inference] In one fixed admissible \(2\times4\) game, every fixed \(O\) covers exactly its \(O\)-estimable discounts, a countable dense set. Any prescribed countable set can be covered by one \(O\) across all admissible games. |
| R2.1 | **PASS** | 99% | [inference] Either reply at an exact midpoint preserves the bracket. Finite-tree rejection preserves every total input law. |
| R2.2 | **PASS** | 99% | [verified: `wyeth2025_fulltext.txt`, lines 462–485] Oracle calls independently sample their replies. |
| R2.3 | **PASS** | 99% | [inference] Bellman iteration justifies the pure refinement, and the evidence ratios converge to one for each fixed window. |
| R2.4 | **PASS** | 99% | [inference] The finite-horizon expectations coincide, and the normalized geometric tail is at most \(\delta^N\). |
| R2.5 | **PASS** | 99% | [inference] Every sampler call made by the prefix scan is at a reachable, positive-evidence history. |
| R2.6 | **GAP in the criteria wording** | 98% | [inference] Both closure checks pass. The older requirement that the probability approximator belong to \(\mathcal C_O\) restates `DetEst` and must fall under the same exception. |

## 1. R1 — A fixed game separates the discounts

[verified: `H5_COMPLETION_CRITERIA.md`, lines 10–15, 59–63; `BATCH5_H5_PAPER_PROOF.md`, §§1–3] The fixed decisions require one instance for every real discount. `BRClosed` tests the candidate at each history with positive candidate history mass and positive evidence, against all comparison policies. The round-one construction is for general `RewardableZeroCounterGame`s.

[inference] **Exact theorem.** There is a fixed `RewardableZeroCounterGame` \(G_\square\) such that, for every binary step reflective oracle \(O\), no policy, even an unrestricted one, satisfies that history-wise optimality condition at two distinct discounts for \(\xi^O\) in \(G_\square\). Consequently \(\mathrm{BRClosed}(\Pi_O,\xi^O,G_\square,\delta)\) holds exactly at the \(O\)-estimable discounts. Conversely, for any countable \(S\subseteq[0,1)\), one \(O\) gives `BRClosed` for every \(\delta\in S\) and every admissible game, with the fixed prefix dictionary for each pair of dimensions.

### The separating game and a prediction bound

[inference] Use the four payoff columns \((1,0),(0,1),(0,0),(1,1)\). The first two supply the zero counters and their positive replies. The zero column gives `stageCap = 0`, and the one column gives `rewardGap = 1`. Call the rows early and late. All test rewards below can be supplied by the zero and one columns, independently of the learner’s action in the reward round. The opponent reads the learner’s choice from the previous history, respecting simultaneity.

[verified: `lean_FiniteGames.lean`, lines 108–157] This matrix satisfies the stated game fields. An observed percept contains the opponent column and the rational payoff. On legal histories, component likelihoods multiply the successive opponent move probabilities.

[inference] Let \(\mu\) be any opponent with an ordinary computable, almost-surely halting sampler. It has a base index of weight \(w>0\) in \(\xi^O\), by the law-preservation argument in §2.1. For a fixed policy \(\pi\), write \(P=\mu^\pi\) and \(Q=(\xi^O)^\pi\) for the joint trajectory laws. At every finite prefix, \(Q(h)\ge wP(h)\). Along \(P\)-almost every path, the posterior weight \(wP(h_t)/Q(h_t)\) is eventually bounded below by some \(\beta>0\). Indeed, \(Q(h_t)/P(h_t)\) is a nonnegative \(P\)-supermartingale with expectation at most one, so it converges to a finite limit, and it is bounded below by \(w\). The policy factors cancel from this posterior ratio.

[inference] For each fixed \(H\), the total variation distance between \(P\) and \(Q\) for the next \(H\) rounds, conditional on \(h_t\) and following \(\pi\), goes to zero \(P\)-almost surely. To see this, domination bounds the KL divergence of every finite trajectory by \(\log(1/w)\). The chain rule bounds the sum, over \(t\), of the expected \(H\)-round conditional divergences by \(H\log(1/w)\), since each one-round term occurs at most \(H\) times. Pinsker’s inequality then gives a finite expected sum of squared total variation distances. This holds simultaneously for integer \(H\). If the first action has \(\pi\)-probability at least \(1/2\), conditioning on that action increases the distance by at most a factor of two, since both laws assign it the same probability. For the other first action, we will use the posterior lower bound on \(\mu\) instead of a prediction claim.

### Two positive discounts

[inference] Fix \(0<d_-<d_+<1\) and a rational \(r\in(d_-,d_+)\). Use **one** computable opponent \(\mu\) that runs blocks of types \(N\ge2\) in a computable schedule visiting every type infinitely often. A type-\(N\) block has length \(H=N^2+2\), with offsets starting at zero. At offset zero the opponent plays the zero column and records the learner’s row. Following early, it offers a unit reward at offset \(1\) with probability \(r^{N-1}\). Following late, it supplies a certain unit reward at offset \(N\). All other rewards in the block are zero. Block timing and the earlier row are recoverable from the history, and all probabilities are rational.

[inference] Use unnormalized returns for this comparison, since \(1-d>0\). The two expected block returns under \(\mu\) are
\[
B_{\rm early}(d)=d\,r^{N-1},\qquad B_{\rm late}(d)=d^N.
\]
At \(d_-\) the late-to-early ratio tends to zero as \(N\to\infty\). At \(d_+\) the early-to-late ratio tends to zero. At either discount the post-block bound \(d^H/(1-d)\), divided by the better block return, also tends to zero.

[inference] Suppose the same \(\pi\) were optimal at both discounts. Take a path on which the posterior and prediction bounds hold. Choose one \(N\) large enough that at both discounts the worse block return and the tail bound are each less than \(\beta/4\) times the better block return. This choice comes **after** the posterior bound is obtained. Using a different opponent code for each \(N\) would give no such control of its prior weight. At a sufficiently late block of this fixed type, the conditional prediction error in expected block return, given a modal row of \(\pi\), is also less than \(\beta/4\) times the better block return at each discount.

[inference] The modal row is the worse row for one of the two discounts. Its return in the mixture, forced for one round and then followed by \(\pi\), is less than \(3\beta/4\) times the better block return. Forcing the better row and then following \(\pi\) earns at least \(\beta\) times that return, from the posterior contribution of \(\mu\) alone. This history has positive \(\pi\)-mass and evidence. At an optimal history, every row in the support must attain the policy’s value when forced for one round. The policy value is the average of these forced values and optimality bounds each from above. The strict improvement over the modal row contradicts this equality.

### Zero discount and the exact fixed-oracle range

[inference] For \(0\) versus \(d>0\), use the same block schedule with rational \(0<r<d\). At offset zero play the column \((1,0)\) with probability \(r^N\) and the zero column otherwise. Only late gets a further reward, a certain unit reward at offset \(N\). For each fixed \(N\), next-round prediction at sufficiently late blocks makes early the unique myopic best row, since the true immediate expected gap is \(r^N>0\). A common optimal policy must therefore choose early there. Its true block return is \(r^N\) while forcing late contributes at least \(\beta d^N\) to the mixture return. Choose \(N\) so that \(r^N+d^H/(1-d)<\beta d^N/2\), then take a late enough occurrence that the prediction error is below \(\beta d^N/2\). This contradicts optimality at \(d\).

[inference] These tests preclude reuse of a policy at two discounts in \(G_\square\), even though its reachable histories can depend on the policy. They yield a countable bound because \(\Pi_O\) has countably many machine codes. The bound can be sharpened to an exact characterization. Here \(O\)-estimability means a single \(O\)-program returns certified rational approximations at every requested precision, allowing different correct estimates on different runs.

[inference] For necessity, fix a sampler code \(\pi\) optimal at \(d\) and hard-code a rational \(u\) with \(d<u<1\). On \([0,u]\), enumerate rational open intervals certified to contain only discounts at which \(\pi\) fails. A certificate consists of a legal history with certified positive \(\pi\)-mass and a strictly better comparison policy. It suffices to enumerate finite pure plans with a constant tail. Finite expectimax supplies such a plan whenever there is a strict improvement, by making the uniform tail bound \(u^N\) small enough. Sampler probabilities and posterior probabilities have certified \(O\)-estimates, so interval arithmetic on finite-horizon returns, with the tail bound, certifies a neighborhood of every failure. Each legal history has positive evidence by pure coverage. The complement of the enumerated intervals in \([0,u]\) is the singleton \(\{d\}\) by separation. To approximate \(d\), search for a finite collection of certified intervals covering the compact complement of a rational window of the requested width. A window containing \(d\) in its relative interior admits such a cover. This gives a halting \(O\)-estimator for \(d\).

[inference] For sufficiency, sample the posterior by drawing a prefix code and replaying the recorded opponent moves under that same index until a trial matches. The acceptance probability is \(E(h)>0\). The resulting predictive sampler gives certified probability estimates via reflective brackets. For an \(O\)-estimable \(d<1\), find a certified rational upper bound below one and use it to truncate expectimax. The optimal action values \(Q^*(h,a)\) are then \(O\)-estimable. Sample a bit with parameter \((1+Q^*(h,a)-Q^*(h,b))/2\) and query its machine at \(1/2\). Every strict comparison is correct and either result at a tie is valid. A finite tournament selects only maximizers. Bellman iteration verifies optimality, and a computable fallback on illegal histories makes the sampler total almost surely. At zero, use immediate action values. [verified: `wyeth2025_fulltext.txt`, Theorems 8–9 and 18, lines 528–578, 768–836]

[inference] For a prescribed countable set \(S=\{d_j\}\), reserve the cutoff \(d_j\) on input \(j\) of an oracle-free looping bit machine. The subset extension gives one global step reflective oracle with those cutoffs, and a policy machine may hard-code the finite index \(j\). This proves simultaneous coverage of any prescribed countable set, including \(\forall d\,\exists O\). For \(G_\square\), each fixed-oracle covered set is countable, dense, meagre and null. Strengthening the fixed oracle cannot change the countability bound. Giving a policy a real \(d\) as an extra input, or exposing it through the game encoding, changes the policy domain or the fixed game instance. In the stated model, the history records only completed rounds. [verified: `wyeth2025_fulltext.txt`, Appendix C, lines 1803–1816; `lean_Core_Computability.lean`, lines 33–41]

## 2. R2 — Audit of the synthesis

### 2.1 Lemma A and \(C_B\) — PASS

[inference] For an almost-surely terminating bit machine with parameter \(q\), keep the interval closed at the queried midpoint. Either answer at \(q\) preserves the invariant. The interval converges to \(q\), and comparison against an independent uniform real terminates almost surely and samples the original law. For a finite alphabet, a raw rejection machine at a positive-mass prefix of a total sampler terminates almost surely and produces the correct conditional bit. The completed tree walk therefore never enters a zero-mass prefix, by induction on depth. For a partial sampler, an individual raw rejection attempt can hang. The bit completion at that node still supplies an almost-surely halting sampler, which is all totalization requires there. Thus complete-then-wrap gives exact kernel equality for every child index and weight ratio \(2^{-(k+2)}\) under the injective prefix embedding. [verified: `wyeth2025_fulltext.txt`, Theorems 8–9; `lean_Task1b2.lean`, lines 9–42; `lean_LSCUniversalMixture.lean`, `baseBits`, `wrapBits`, `prior_wrap`]

### 2.2 Lemma B independence — PASS

[verified: `wyeth2025_fulltext.txt`, lines 462–485, 1741–1747] Wyeth explicitly uses independent oracle replies and treats a query as a fresh transition with its specified Bernoulli parameter. LTF specifies a distribution-valued oracle and stochastic invocation in Definitions 1–2 and Example 3, at lines 152–165 and 188–201.

[inference] Freshness is a machine-semantics assumption. It is consistent with LTF’s query interface and explicit in Wyeth. Conditional on the preprocessor output \(u\), the wrapped child starts with fresh private bits and replies, so its conditional output law is exactly its standalone law on \(u\). Memoizing sampled replies would invalidate that reasoning in general.

### 2.3 All-discount \(\neg\mathrm{DetEst}\) — PASS

[inference] If \(\pi^*\) is optimal on its reachable positive-evidence histories, each supported action there maximizes \(Q^*\). A strict \(Q^*\)-deficit with positive action mass would make the policy value less than \(V^*\). A positive-support selector \(s\) induces a pure policy \(\sigma\) whose positive-evidence continuations from the root remain reachable under \(\pi^*\). Iterating the Bellman equality on that subtree gives \(V^*=F_N^\sigma+\delta^N\mathbb E_\sigma V^*(h_N)\); the remainder is at most \(\delta^N\). This proves optimality of the refinement at every positive-evidence history it reaches. `DetEst` supplies such a selector by estimating each action probability within \(1/(4m)\) and taking the first largest estimate. [verified: `lean_Core_Computability.lean`, `exists_pure_selector`, lines 145–200; `lean_FiniteGames.lean`, `optVal_bellman`]

[inference] The covered opponent \(b(h)=\mathrm{counterMove}(s(h))\) puts a fixed positive weight under every prefix of the resulting zero-reward path. Hence \(E_t\downarrow E_\infty>0\) and \(E_{t+N}/E_t\to1\) for each fixed \(N\). The refinement has value at most \(1-E_{t+N}/E_t+\delta^N\). Take \(t\to\infty\) before \(N\to\infty\). A forced best reply to the next counter-column earns at least \((1-\delta)gE_{t+1}/E_t\), with \(g>0\) the finite minimum of the selected best-reply rewards. The next-column probability is unchanged by the forced learner move. This gives the contradiction for every \(\delta<1\) whenever an optimal policy exists. `SelfDom` is unnecessary here. [verified: `lean_FiniteGames.lean`, lines 130–157, 2780–2809; `lean_Task1b2.lean`, `forced_value`, `stable_tail`]

### 2.4 Normalized value — PASS

[inference] Given a legal history, replay likelihoods produce the same posterior as Lean’s `nextMass/evidence`. The encoded percept is the deterministic pushforward \(b\mapsto(b,G(a,b))\). Both truncated expectations start at zero and extend by averaging over the learner action and then this next-column law. For \(0<\delta<1\), Wyeth’s coefficients with \(\gamma_t=\delta^{t-1}\) and \(\Gamma_t=\delta^{t-1}/(1-\delta)\) are exactly \((1-\delta)\delta^k\) at offset \(k\). The induction identifies each truncated sum, and the tail is at most \(\delta^N\). Use Definition 16’s sum for this comparison. With normalized continuation values the continuation coefficient is \(\Gamma_{t+1}/\Gamma_t\). At \(\delta=0\), use Lean’s one-step expectation at every history, since the corresponding absolute-time \(\Gamma_t\) vanishes after round one. [verified: `lean_FiniteGames.lean`, lines 130–181 and 666–670; `wyeth2025_fulltext.txt`, Definition 16 and lines 789–799]

### 2.5 Prefix-scan selector — PASS

[inference] Suppose \(\pi^*\) is pure at every reachable positive-evidence history. Decode and canonicalize the candidate history and return a default on a payoff inconsistency. Scan from the empty prefix, sampling at each prefix and comparing to the recorded row. Stop on the first mismatch. Every queried prefix is legal and reachable by induction, so the sampled answer there is fixed almost surely. If the scan reaches the final prefix, sample there once. The scan makes finitely many calls on each input and has one almost-sure output, so its function belongs to \(\mathcal C_O\). It selects the support at the histories that matter, contradicting §2.3. Thus there is actual mixing at a reachable positive-evidence history, and the mixed actions share the exact optimal action value.

### 2.6 Policy-side hypotheses — GAP in wording

[verified: `BATCH5_H5_PAPER_PROOF.md`, §§1–2, lines 15–31; `H5_COMPLETION_CRITERIA.md`, lines 6, 48–53, 63] Formal H5-A requires a `DetEst` comparator. The older \(\Pi\)-form lists pure-policy inclusion, `forceAction` closure and a probability approximator in \(\mathcal C\), while the correction identifies `DetEst` as the assumption being dropped.

[inference] Both classes contain constants and \(\mathcal C_O\)-pure policies. For `DetEst`, use the exact zero-one estimator and override it at the encoded target history. For \(\Pi_O\), run the pure sampler or apply the same override before sampling. Certified cumulative-probability estimates and a uniform real also show that every `DetEst` comparator belongs to \(\Pi_O\). The four function-class fields hold by ordinary computation, composition, pairing, and finitely many almost-surely correct recursion steps on each input. The repair to the old criteria row is to put “probability approximator in \(\mathcal C\)” inside the `DetEst` exception. Keeping it as an independent requirement would make that row fail for the very best response in §2.3. [verified: `lean_Task1b2.lean`, `forced_value`, lines 1235–1275; `lean_Core_Computability.lean`, lines 38–70]

## 3. Consequence for H5-B2

[inference] **PARTIAL under the fixed decisions.** The prefix prior, both policy closure checks, and reachable tie randomization survive the audit. The obstruction is the game-general all-real `BRClosed` requirement. One fixed admissible game defeats every fixed oracle at all but countably many discounts. The same construction supplies a paper witness at every discount in any prescribed countable family. [verified: `H5_COMPLETION_CRITERIA.md`, lines 10–15 and 48–55]

## 4. Remaining gaps, ranked

1. [inference] **Scope of the negative theorem.** The proof settles the game-general claim using \(G_\square\). It leaves separate questions open for a prespecified game such as `rpsGame`, or for a weaker existential-game claim that may choose a different payoff matrix.
2. [inference] **Criteria wording.** The older \(\Pi\)-form still lists the deterministic probability approximator separately. Its exception needs the explicit clarification in §2.6.
3. [inference] **Constructive tie history.** The proof establishes existence. It does not identify a particular history, which the fixed criterion permits.
