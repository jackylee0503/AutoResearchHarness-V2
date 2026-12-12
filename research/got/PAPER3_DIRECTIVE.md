# Paper 3 종료조건 지시문 (원문 고정본)

채택: 2026-12-12 (사용자 결정). 이 파일이 Paper 3의 **유일한 종료조건**이다. 이전 종료조건(`PAPER3_PLAN.md` 구 §3–§4, M4 "전편 레드팀 ACCEPT/MINOR → STOP")은 이 지시문으로 대체되었다.
원문은 아래에 그대로 둔다. 수정하지 말 것. 해석·진행 상황은 `PAPER3_PLAN.md` §0에 적는다.

지시문이 말하는 "paper3_preprint(1).pdf"는 `research/got/paper3/paper3_preprint.pdf`(2026-12-12 16:43 빌드, `~/Desktop/paper3_preprint.pdf`와 바이트 동일)이다. 지시문이 인용한 번호 4.4 / 4.6 / 5.1 / 6.3 / 7.2는 이 PDF의 Theorem 4.4, Remark 4.6, Theorem 5.1, Remark 6.3, Theorem 7.2에 해당한다.

---

Paper 3 · What does reflective Bayesian play force?

Research directive for the scheduler | Junwoo Lee | 2026-12-12

Treat all targets below as conjectures until checked. Start from paper3_preprint(1).pdf, especially 4.4, 4.6, 5.1, 6.3 and 7.2. Preserve the baseline. Do not edit the manuscript to claim a target before its proof passes review.

0. Freeze the contract

Work first in repeated binary matching pennies, row reward 1[a=b], public histories, independent private randomization, normalized geometric return, fixed computable 0 ≤ δ < 1. Distinguish valid game histories, positive prior evidence, own support, joint support and almost-sure histories. Define continuation regret as best true normalized continuation value minus played true continuation value. Use the player's own coordinates.

Transcribe the actual machine, completion, oracle, strategy, mixture weights, posterior and optimality definitions from Wyeth–Hutter–Leike–Taylor (WHLT), §§ on known games, §8 and Apps C–D. Pin the version. Audit binary first. Separate a raw halting sampler, completed distribution and almost-sure sampler. Prove any conversion used. Check whether the published strategy is globally optimal at all positive-evidence histories. Explicitly track which statements require limit-computable O, computable weights or effective discount tails.

Produce an assumptions ledger for each theorem. Label every object external, implemented under O, implemented under O′, or only represented via completion. Each universal prior must dominate every required opponent with a fixed positive weight across histories. A field in a Lean structure is a hypothesis even if #print axioms is clean. Instantiate the structure non-vacuously. Keep the existing abstract result separate.

A. Force exact mixing inside a single oracle

A1. First target. Fix O, its universal completed prior ξ and a same-O globally ε-optimal strategy π. Write p(h)=π(1|h). Prove for every valid prefix s and every rational ε < t < 1−ε there is an extension h of s with p(h)=t. Prefer a bound on the shortest extension. At ε=0 this forces a dense range containing every interior rational in every subtree. For ε<1/2 it excludes every finite output grid, even one containing 1/2. This concerns probabilities, not bits per random draw.

Proof route to stress-test:

Compile a same-O opponent C_t. Play column 1 if p<t, column 0 if p>t, and accept the oracle's randomization at equality. Verify signs and the completion used by the threshold query. Ensure the queried machine denotes π even at zero-own-mass histories.

If t is omitted below s, C_t is deterministic there and caps π's stage payoff at c=max(t,1−t). The row best response to this deterministic kernel earns 1. Establish positive evidence at s via a full-support component. Use a program that hardcodes the opponent part of s before calling C_t, so conditional dominance below s follows even if C_t itself would never generate s. Derive the new constant w_s explicitly.

Generalize Paper 3 Thm 5.1(b) from stageCap to any deterministic cap c<1. Use uniform row probing on L-step blocks to transfer both played and deviating values. The gap is 1−c−ε. Prove a finite-depth hit by assuming omission only to the end of the last tested block. Audit the tail and rounding constants anew. No off-policy conclusion from on-policy merging alone.

Independently try to break A1 with an unreachable prefix, a completion that changes the tested probability, or a strategy specified only on path. A proof for an empty class fails.

A2. Stronger target. Replace t by any same-O samplable target t(h) in [ε+κ,1−ε−κ], κ>0. Compare with a fair mixture of π and the complement of the target at threshold 1/2. Verify independent sampling and termination. Seek exact coincidence somewhere in every subtree. For exact optimality test whether the interior range equals all interior same-O samplable probabilities. Do not assert simultaneous hits on a single path.

A3. Actual play. Against C_{1/2}, seek eventual exact equality p(H_n)=1/2 almost surely when ε<(1−δ)/2. At every history true played value is ≤1/2. At a non-tie, predict the deterministic column and then play security forever under the prior. Let d be current forecast TV and D the absolute played continuation value error. Prove
((1−δ)/2−ε) 1[non-tie] ≤ (1−δ)d + D.
Bound E sum d² by log(1/w)/2 using natural-log KL and Pinsker. Test D ≤ E[sum_{j≥0} δ^j d_{n+j} | H_n] by Bellman recursion along actual play. Then E sum D² ≤ log(1/w)/(2(1−δ)²). Derive an explicit expected total count of non-ties, then almost sure finiteness. At ε=0 test convergence of C's own mixing to fair. This is a specially constructed opponent, not necessarily another Bayesian player.

A4. Quantitative generalization. For mutual dominance use the same estimate with both priors. For stage saddle gap g=max_a u(a,q)−min_b u(p,b), test
E sum_n [((1−δ)g_n−ε₁−ε₂)_+]² ≤ C(δ) log(1/(w₁w₂)).
Derive constants, give a lower-bound family, distinguish occupation counts from a last-error time. No uniform margin assumption. Try the converse under explicit coverage conditions only. For k-action identity payoff test an oracle argmin of p_i/t_i. Missing an interior target forces a proper minimizing face. Start with max t_i<1/(k−1) and audit the continuation argument.

B. Decide local stability of actual reflective agents

Run B in parallel with A after 0. A1 would obstruct using the uniformly biased policy in 4.4 as a same-oracle global optimizer at small ε. Do not spend a campaign trying to compile a provably excluded selector.

B0. Freeze the experiment before searching. Fix game, δ, enumeration, positive weight scheme and two published exact-response program templates A₁,A₂, including tie rules. At (O,O) recover the positive convergence theorem, including its exact mode of convergence. Define d(O,O′)=sum_{j≥1}2^(−j)|O(Q_j)−O′(Q_j)| on a fixed effective enumeration of all typed query coordinates. Prove the topology is pointwise. Also record completed-kernel distances on finite histories. Query-prefix proximity alone makes no uniform-in-history claim.

B1. Flagship negative target. Find one limit-computable reflective O, a fixed c>0 and limit-computable reflective O_n→O such that for every n the profile (A₁^O,A₂^{O_n}) is individually globally exact under the corresponding universal priors, and
Pr(limsup_t combined true continuation regret at H_t ≥ c) ≥ c.
Keep all templates and weights fixed across n. Demand convergence of finite-play distributions for every fixed horizon too. Seek positive time density or almost sure failure as upgrades. Compare against both matched controls (O,O) and (O_n,O_n). A stronger variant uses sup-query distance if the topology admits nontrivial perturbations. Prove non-isolation before spending resources. A moving δ, moving program, arbitrary external kernel, or one rare supported history fails B1.

B2. Positive competing target. For the same contract prove local continuity of the probability of limsup regret exceeding each fixed threshold, or a stronger modulus. First prove stability under mutual cross-dominance, then under joint path absolute continuity with the requisite conditional merging. Test necessity separately. Show any proposed sufficient condition holds on a nontrivial family of distinct oracles and is checkable independently of the conclusion. If only a restricted result is obtained, record B1 as open.

B3. Search order. Begin with two arbitrary distinct reflective oracles and fixed exact templates. Try finite constraints on oracle answers, retaining reflectivity and exact Bellman ties. Audit infinite extension, effective choice and positive probability separately. Appendix C allows extending a closed subsystem. It does not automatically preserve arbitrary finite answers or yield an effective extension. Test whether cross-coverage is forced. Then attempt a convergent sequence with a fixed base. If exact mismatch resists, study ε_n→0 separately, with actual same-oracle implementations and fixed δ. A negative result for a weaker model cannot settle B1.

C. Secondary branches

§6. Hold one game, policy, coverage and discount quantifiers fixed. Compare defective, explicitly completed and arbitrary measure priors. Check whether completion preserves the relevant coverage. Produce a matched separation or a theorem ruling it out.

§7. Prove renewal recurrence almost surely for the existing construction, check all exact selectors, and estimate frequency. Separately bridge per-query error to kernel TV with explicit query counts, stopping tails and posterior denominators. Supply an amplification counterexample without these bounds. Keep dogmatic misspecification separate from correct Bayesian mixtures.

§4.4. Any normalized prior that plays the role of Ξ may admit the same contradiction. Check measurable uncountable mixtures. Count only non-dominance of the mixture, never exclusion from every zero-weight component. Test whether a countable class of all limit-computable opponents changes the quantifier over the covering O*.

Search prior work for exact range, tie forcing, diagonal policies, diversity, purification and prediction of rational play. Compare theorem by theorem with Nachbar 1997/2005, Foster–Young 2001, FTC 2015, LTF 2016, WHLT 2025 §8 and later versions/citations. Record the closest proposition and a derivation attempt. A corollary must be called a corollary.

Scheduler and stop conditions

Use four work queues. Q1 handles semantics and compilation, Q2 handles A1–A2 then finite bounds, Q3 handles A3–A4 then positive stability, Q4 attacks B1 and independently falsifies claims. Rotate reviewers after each milestone. Prioritize 0, A1, A3 and B over C. Save a small state packet per node with statement hash, dependencies, exact quantifiers, proof or counterexample, unresolved step, cost and next falsifier.

After three independent failed approaches to an unchanged lemma, freeze that approach and route to countermodel search or assumption analysis. After two cycles without a stronger proved statement, smaller countermodel or new invariant, checkpoint the branch as OPEN. Resume only with a new idea. A timeout is never a proof. Respect the operator's global compute budget.

Release gates

Every headline has a pinned source statement, plain-language quantifiers, Lean declaration, nonempty instance, reproducible clean build, axiom report and independent statement audit. No sorry, admitted obligations, hidden conclusions in fields or silently strengthened premises. If the oracle layer is a cited external theorem, mark the formalization conditional and identify the remaining bridge.

A paper on forced mixing can stop after 0 + A1 + A3 + at least one of A2 or A4, with the closest-prior-work audit and a boundary example. State precisely which reachability notion holds. No local instability headline.

Keep the local knife-edge headline only after B0 + B1 + matched controls + a positive recovery theorem with a genuine instance. If B2 rules out B1, publish the stability result and retire that headline. For a classification claim require necessary and sufficient conditions on a fixed nontrivial domain.

The strongest campaign stop requires gates 1–2 and a resolution of B1 by proof or negation under the frozen contract, with an independently reconstructed proof and a reviewer packet. Leave weaker results in a separate ledger. Never use reviewer enthusiasm, theorem count or elapsed time as evidence.

First return the exact 0 ledger, the minimum missing lemma in A1, an adversarial test of A3, and the frozen B0 contract. Then continue automatically through unblocked tasks.

Primary references

https://arxiv.org/abs/2508.16245

https://arxiv.org/abs/1609.05058

https://arxiv.org/abs/1508.04145
