# Paper 3 continuation order (adopted 2026-12-13, verbatim, do not edit)

Source: user-supplied "Forced_Mixing_Continuation.md". Supersedes the minimum stop line of
PAPER3_DIRECTIVE.md / PAPER3_PLAN §0.4 (the directive itself stays in force). Working notes and the
claim ledger live in CONTINUATION_LEDGER.md, not here.

---

Paper 3 continuation order · close the endpoints and build the oracle bridge

Use this as the next scheduler prompt. Baseline is forced_mixing_preprint.pdf v0.1, §§2–9, and the corresponding Lean commit. Preserve the earlier knife-edge draft and its modules. The previous GoT_Harness_Mission.md supplies context. This order supersedes its early stopping rule. Do not start Paper 4. Treat every new claim below as a proof target. Do not stop after the first publishable theorem.

Scheduler contract

Locate VerifyPaper3.lean and print the precise statements of the §8 declarations, definitions of evidence and value, the time indexing convention, and the build environment. Pin the baseline commit. Reproduce the baseline from a clean checkout before final release. If an assumption differs, record the mismatch and repair the reduction. Preserve all prior theorem statements. Never weaken the target silently. Suggested module names below are new names.

Run four independent queues. Q1 handles E and then E+. Q2 handles F and G. Q3 handles T and S. Q4 handles R and B, plus isolated replays by a reviewer outside the proof author chain. Feed G the local inequality from F as soon as frozen. Use narrow imports and separate verification entry points. Exchange statements, counterexamples and exact assumptions. Avoid passing entire proof histories between workers.

Statuses are PROVED_LEAN, PAPER_PROOF, CONDITIONAL, REFUTED, OPEN and BLOCKED. Distinguish axioms from parameters, typeclasses, structure fields and external theorems. Record the strongest failure witness and next independent approach. After three failed routes to one lemma, checkpoint and change approach or work on an unblocked node. Do not count a timeout as a refutation. Work within the configured budget. Never pay for a new run merely to rename a result.

E · Resolve equality in Theorem 4.1

Target E1. Put b=1−δ, ε=b/2, 0≤δ<1. Under §2 and §4 assumptions with w=1 and on-path ε-optimality, prove S_k=0 for every k. In fact at every jointly supported history p=1/2. For each fixed own action sequence, dominance with w=1 and total mass at most one forces equality of the two finite-prefix laws. Derive conditional equality on positive histories. Alternatively use L3 and L4 to obtain d=D=0 on the actual finite tree. At a non-tie the first-stage true payoff is 1/2−|p−1/2|. Future payoff is at most 1/2 by L1. Matching the deterministic column and playing security afterwards creates a strict gap b(1/2+|p−1/2|)>b/2. Retain the strict term discarded in L2.

Target E2. For every δ in [0,1) and every prescribed lower dominance constant 0<w<1 construct a full-support predictive kernel μ, true threshold opponent ν and full-support globally b/2-optimal π under pointPriorOf μ, with μ≥wν on every history, for which non-ties occur infinitely often on every actual path. Prove sup_k S_k=∞ as a direct finite-tree theorem. The given w need not be the best constant. Prove the best one is strictly below 1. This is an abstract-prior witness. Do not call it a WHLT instance.

Use the following proposed construction. All kernels depend only on depth n, starting at zero. Choose a=min(1/8,(1−w)/2), K≥1 with δ^K≤a. Define

q_j = a·2^(−j)
n_0 = 0,  n_{j+1} = n_j + K(j+1).

At n_j use p=π(1)=1/2+q_j/2, ν(1)=0, μ(1)=q_j. Else p=ν(1)=μ(1)=1/2. All entries use the row's coordinates. The threshold condition concerns ν, not μ.

For a valid ν-supported history, μ mass divided by ν mass is the product of (1−q_j) over earlier event times. Finite induction bounds the product below by 1−Σq_j ≥1−2a ≥w. Other histories are trivial. The first event gives a ratio 1−a<1. The predictive kernel μ has full support even on histories impossible under ν. Distinguish a dominance constant from an explicit prior atom on ν.

Since μ ignores the row actions, the maximal stage payoff is 1−q_j at event j, attained by row 0. Fair rounds have zero loss. The exact stage shortfall is
ℓ_j = (1/2+q_j/2)(1−2q_j) = 1/2−q_j/2−q_j².
Prove the finite-horizon comparison for every deviation, including history-dependent policies, by recursion. No interchange of a supremum and subtraction without proof.

Scale losses by removing the normalization b. For the event gap m_j=K(j+1), δ^m_j ≤ a^(j+1) ≤ q_j. Hence ℓ_j + δ^m_j/2 ≤1/2. Backward induction for every finite truncation gives total discounted loss at most 1/2 from every event, and hence from every start time. Restore b and take the supremum. A Lean-friendly alternative is a potential U(n)=δ^(nextEvent(n)−n)/2. Prove ℓ(n)+δU(n+1)≤U(n)≤1/2. Treat δ=0 with exponent zero explicitly.

Every path has a non-tie exactly at the n_j. Prove S_(n_j+1)=j+1. This gives a deterministic witness, with no Borel–Cantelli step. Combine E1, E2, Theorems 4.1 and 5.1 in a single truth table. Update the abstract's strict/weak inequalities precisely.

The companion check_forced_endpoint.py tests finite arithmetic. Do not use it as proof. Try the counterchecks w→1, δ=0, impossible true histories with positive subjective evidence, switching row actions, and using a fresh latent draw by mistake.

E+ optional strengthening. Test q_j=a/((j+1)(j+2)), choose gaps with δ^m_j≤q_j and m_j=O_δ,w(log(j+2)). Prove a non-tie count Ω_δ,w(k/log(k+2)) for large k. For δ=0 test every round. Do not claim an optimal growth rate without a converse.

F · Solve the fair-response problem in §9

Use r(h)=ν(1|h), z(h)=|r(h)−1/2|. Under Theorem 4.1's dominance and on-path optimality hypotheses, allow any ε≥0. Keep L1, L3, L4. Replace L2 with

[b z(h)−ε]_+ ≤ b d(h)+D(h).

At every supported history choose the true majority column once and then play security forever. Its prior value is at least 1/2+b(z−d). The played prior value is at most 1/2+D. At ε=0 this gives, uniformly in k,

E Σ_{t<k} z(H_t)² ≤ [1+b^(−4)] ln(1/w).

Use natural logs. Derive ε=0 almost-sure convergence r(H_t)→1/2 via finite expected energy. Do not infer eventual exact equality of r. Recover the old non-tie count by z=1/2 on non-ties. Keep the two distinct conclusions about p and r explicit. Formalize the path measure and monotone-convergence step for this statement and Corollary 4.2, or label them paper-only. Reuse that path measure for G.

G · Two Bayesian players, no uniform margin

G1. First prove the finite-horizon statement for matching pennies. Then extend to finite simultaneous constant-sum games with payoffs u and 1−u in [0,1], known stage game, public monitoring, fixed common δ, independent player draws, measure-kernel priors and mutual dominance w_i>0. Reuse the earlier paired-game coordinate transport. Require security certificates at the same value. Let p,q be actual action distributions and g=max_a u(a,q)−min_c u(p,c). For every k target

E Σ_{t<k} [b g_t−ε_1−ε_2]_+²
   ≤ 2(b²+b^(−2)) ln(1/(w_1 w_2)).

For each player use one true best stage action then security. Sum and cancel true played values exactly, yielding RHS locally b(d₁+d₂)+D₁+D₂. Square by four-term Cauchy and apply L3–L4 separately. Audit whether finite-horizon L4 carries a tail, and remove it before the stated bound. Never transfer an arbitrary off-path deviation by on-path merging. At ε_i=0 derive almost-sure g_t→0 and expected gap-exceedance counts. Do not claim a deterministic last-error time. Show how to reuse this lemma in the Paper 4 upper bound without adding extra hypotheses.

G2. Stronger patience dependence. Replace TV recursion by a geometric stopping time with event probabilities bδ^j. Normalized value is the expected reward at the independently selected time. Apply Pinsker to the law of the stopped trajectory under the played policy, using the same conditional starting history. The KL chain rule should give

D_t² ≤ (1/2) E_t Σ_{j≥0} δ^j KL_{t+j},
E Σ_t D_t² ≤ ln(1/w)/(2b).

Implement a finite truncated stopping experiment with a zero terminal reward, then pass to the limit uniformly. Verify the stopping law includes the current column. This improves b^(−2) to b^(−1) in G1 and b^(−4) to b^(−3) in F. Also try the L² triangle bound (b+b^(−1/2))² in G1. Keep the old constants if stronger ones fail.

G3. Matching lower family in log weight for fixed δ. In matching pennies prescribe N stages of (row 0,column 1) then fair independent play, at every history. Each player's belief is a one-time mixture of the true time-only opponent with mass w=4^(−N) and an open-loop base with mass 1−w. The row base assigns column 1 probability 1/4 and the column base assigns row 0 probability 3/4 during the script. Bases go fair afterwards. Check the sign of the column's best response. At t<N the posterior odds of truth for the row are ≤w·4^t/(1−w)≤1/3, or zero after an impossible observation. The predicted column-1 probability is then at most 7/16. The column wants 1 at every scripted step. Actions cannot manipulate future observations in either model. Prove global exact optimality on the full tree for all δ, using conditional reward comparisons. Show g=1 for N steps, then zero, giving b²N on the left. To rule out an artificially tiny certificate, compute the maximal dominance constants at the last scripted opponent prefix, w+(1−w)4^(−N) and w+(1−w)(3/4)^N. This establishes order in log weight at fixed δ only. Search separately for sharp joint dependence on patience. No universal RO claim.

T · Finish moving targets inside the same oracle

Keep the rational comparison and moving-target reductions distinct. Fix a single O, π and t as uniformly almost-surely halting same-O Bernoulli samplers on each valid history with fresh private randomness, t in [ε+κ,1−ε−κ]. Construct an actual program Z that flips a fair coin, then samples π or the complement of t. Its probability of 1 is (1+p−t)/2. Query O about Z at threshold 1/2. Return the complement of the oracle answer to the column, so p<t gives 1 and p>t gives 0. At equality allow any response. Hardcode any finite prefix s. Prove the program is in the dominated class, including zero-own-mass histories and coordinate conversion. Derive Theorem 3.3's exact hypotheses rather than assuming them.

For exact optimality prove that the set of interior probabilities in every subtree equals the set of interior same-O samplable constants. One inclusion uses hardcoding h, the other uses constant target samplers and some positive margin. Check which real parameters are mathematical witnesses and which must be supplied as machine code. A completed distribution alone is not automatically a terminating sampler. State every external conversion lemma. No single-path claim.

S · Eliminate conditionality in two distinct senses

S1. Direct semantic existence. Before tackling all WHLT, prove there exists a globally optimal π and a ThresholdSemantics for that very π. Proposition 6.2 in isolation does not do this. Work on the compact convex product of the row strategy and all threshold kernels indexed by finite prefixes and rational thresholds. Fix positive summable weights summing to one. Choose a component that replays each given history to give a uniform positive evidence floor for that history. Each column coordinate obeys replay where applicable, the threshold rule beyond the prefix, both actions allowed at equality, and is unconstrained on irrelevant branches. The graph is closed. Define the prior from the current kernel coordinates. The row correspondence gives simplex-supported maximizers of forced-first-action optimal values at each history. Establish continuity via finite-depth approximation, summable tails and positive evidence. Use Fan–Glicksberg, or prove finite-coordinate fixed points and the finite intersection property on the compact product. Verify all-history Bellman optimality and instantiate Theorem 6.3. This proves semantic joint existence only. Do not call the resulting family a reflective oracle. Check whether the paper's term "reflective bridge" needs splitting.

S2. Literal oracle bridge. Track actual finite-alphabet probabilistic machine semantics, reflectivity, completion, estimability, sampling, dominant ζ, policy compilation and Bellman optimality in separate declarations. Follow WHLT v1 §§6–8 and Apps C–D at the pinned hash. Use the single-component prior with kernel ζ in the column coordinates. Dominance does not identify posterior ratios. Keep arbitrary real δ in abstract lemmas and identify exactly which computable δ and effective tails the machine result uses. Pin each remaining external lemma and attach an independent derivation to each missing implication. A reformulated structure containing the desired existential conclusion is a failure. If actual formalization remains incomplete, report S1 as proved only at its true level and S2 as conditional.

R · Mandatory audit

Reproduce the two pending §9 gates. Clean-clone build of VerifyPaper3.lean with pinned toolchain and dependency revisions, then independent per-headline audit of exact quantifiers, signs, coordinate transport, normalization and quantification over strategies. Include two-component non-vacuity examples for 3.2 and 3.3 with 0<w<1, both components nonzero and the asserted inequality binding at a genuinely tested history. If global optimality creates an obstruction, report it explicitly. Formalize Corollary 3.4. Correct any abstract claim about "all results" if corollaries still live only on paper. Do not state that the actual oracle bridge passed merely because #print axioms is clean. Preserve the prior-work audit and extend it for new claims.

B · Separate research branch, not a substitute for E–S

Continue B0–B3 of GoT_Harness_Mission.md. First freeze two exact response templates, enumeration, weighting, fixed computable discount, matched controls and pointwise oracle metric. Seek two actual distinct oracles before a convergent sequence. In parallel test the positive theorem under cross-dominance using G. For any continuation-regret claim, control off-path deviations separately. In binary matching pennies stop at the first large saddle gap within a fixed lookahead. Until then all played probabilities are bounded below. Transfer the stopped event by a finite likelihood-ratio bound under deviations, then bound the discounted tail. Show that the cross-coverage assumptions hold on some distinct-oracle instances. Merely specifying that the queries differ is insufficient. Neither S1, E2 nor G3 constitutes a mismatch result. Keep the frozen title retired unless the old B release gate passes. Retain older C questions in the backlog, without conflating them with the current draft.

Exit criteria and handoff

Batch 1 requires E1, E2, F, G1 binary, G3 and a precise status for R. Continue immediately.

Batch 2 requires G1 finite games, T at the same-O sampler level, S1 and the clean replay / independent audit. Attempt G2, E+ and the path-measure corollaries. Continue to S2 and B until resolved or a concrete blocker/budget boundary is documented.

Full completion means every requested statement has a reproducible proof or a checked counterexample under the original quantifiers, including S2 and a resolution of B1 under its frozen contract. Do not mark the entire mission done upon publishing a stronger forced-mixing paper. A weaker theorem leaves its parent OPEN.

Return a compact claim ledger, exact theorem declarations, build logs, assumptions diagram, counterexamples, corrections to §§1, 4–9 and the next unresolved mathematical obstruction. Distinguish actual submission readiness from progress. Avoid additional paper generation before the theorem audit.

First action: print the baseline theorem signatures and start E1/E2, F/G1, T/S1 and R/B0. Do not ask for routine intermediate approvals.
