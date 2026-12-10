<!-- B_revised · codex · 2026-12-10 12:57 -->

## 0. Verdict table

| Item | Revised verdict | Reason |
|---|---|---|
| W1 | Passes | [inference] A deterministic \(O\)-computable function has a unique output with probability one on every valid typed input. This class satisfies all four `ClosedClass` fields. |
| W2 | Passes with repair (b) | [inference] Wrapping an already completed child sampler gives exact kernel equality, an injective embedding, and one positive weight factor for all components. |
| W3 | Passes | [inference] The repaired mixture has an exact Bayesian predictive sampler. Reflective comparisons give an exact best response at every compatible history for each computable discount. A discount-specific oracle handles any given real \(\delta\in[0,1)\). |
| W4 | Passes | [inference] The policy class has the required closure properties. The constructed optimum has a randomized estimator, fails `DetEst`, and genuinely randomizes at a reachable positive-evidence history where optimal action values tie. |
| W5 | **`DetEst` is the sole break point for this witness** | [inference] The other H5-A premises hold at their stated strength. The proof of failure for this optimum is independent of the pending Lean proof of H5-A. |

### Responses to the referee

1. **FIXED — Wrapper identity.** [inference] The looping-program example below refutes automatic completion–wrapper commutation. Repair (a) works for a designated compiler under additional oracle constraints. The witness uses repair (b), which obtains the exact identity for any reflective oracle.
2. **CONCEDED — Finite-output clipping.** [inference] Clipping can discard raw mass on defective inputs. The revised proof uses it as a totalizer that preserves every full output law. That property suffices for pure coverage and exact self-dominance.
3. **FIXED — Scope of LTF’s optimality result.** [inference] The proof identifies the exact posterior environment by rejection sampling, gives its binary percept encoding, and extends the comparison argument to finite actions. The case \(\delta=0\) uses a separate one-step argument.
4. **FIXED — Real-discount quantifiers.** [inference] A single oracle and the associated priors work for all computable discounts. For arbitrary real discounts the result is \(\forall\delta\,\exists O\,\forall m,n,G\).
5. **FIXED — Failure for the constructed best response.** [inference] A direct counter-opponent argument rules out a deterministic support selector for this particular optimum. It yields both \(\neg\mathrm{DetEst}\) and reachable tie randomization.

## 1. Definitions

[verified: `BATCH5_H5_PAPER_PROOF.md` §1; `lean_Core_Computability.lean`, `RationalCode`, `History.encode`, and `Policy.Computable`] `ClosedClass` has fields C1 (`of_computable`), C2 (`comp`), C3 (`pair`), and C5 (`nat_rec`). `DetEst` requires one function in the class that returns a rational approximation with error at most \(2^{-k}\) on every encoded history, action, and precision input. `BRClosed` compares against every policy at every history with positive policy mass and positive evidence.

[inference] Fix a binary reflective oracle \(O\). For `Primcodable` types \(\alpha,\beta\), put \(f:\alpha\to\beta\) in \(\mathcal C_O\) if a single probabilistic \(O\)-machine, given the code of any \(x:\alpha\), halts with the canonical code of \(f(x)\) with probability one. The probability is over both private coins and oracle answers. Determinism is a property of the returned value. Let \(\Pi_O\) consist of the action laws of \(O\)-machines that return a valid action almost surely on every encoded history. A sampler can handle other valid rational representations by decoding and re-encoding the history.

[verified: `lean_LSCUniversalMixture.lean`, `decodeHistory`, `wrapKernel`, `CoversComputablePureOpponents`, `PreprocessorSelfDominating`, `baseBits`, `wrapBits`, and `evalKernel`; `lean_Task1b2.lean`, lines 23–57] Pure coverage requires exact component equality and positive weight. Self-dominance requires an injective embedding, exact wrapped kernel equality, and a positive weight bound uniform over components. The computable construction uses base codes and wrapper prefixes.

[inference] For each pair \(m,n\ge1\), enumerate finite-output oracle programs by \(j\) and use the index set of valid words
\[
B_j=01^j0,\qquad W_j=11^j0,\qquad
p ::= B_j\mid W_jp,\qquad w_p=2^{-|p|}.
\]
At \(B_j\), totalize program \(j\) as an opponent sampler. At \(W_jp\), run \(j\) on the encoded history, decode its valid result as a history, and call the **already totalized** child sampler on that history’s canonical encoding. Totalize this composite program too, treating invalid outputs as divergence. Write \(S_p\) for the resulting sampler, \(K_p(h)\) for its output law on \(h.\mathrm{encode}\), and \(\xi^O_{m,n}=((w_p,K_p))_p\). Section 2 supplies the totalizer.

## 2. Proofs for W1–W4

### W1. Closure of deterministic \(O\)-computable functions

[inference] C1 runs an ordinary computable implementation. For C2 and C3, run the component implementations in sequence. Each successful call yields the required typed result with probability one, so the next call receives a valid input. For C5, run the seed and then the step program \(k\) times on input \((a,k)\), passing the prescribed index and accumulator. Induction gives the correct result almost surely because each input requires only finitely many calls. Thus randomized oracle answers are compatible with all the required closures.

### W2. Exact pure coverage and self-dominance

[verified: `ltf2016_fulltext.txt`, Definition 2 and §2.2, lines 175–200; `wyeth2025_fulltext.txt`, lines 518–526 and Appendix C, lines 1803–1816] LTF’s binary completion searches thresholds for a particular machine–input pair. Reflectivity forces answers below the raw mass of output \(1\) and above one minus the raw mass of output \(0\). Wyeth explicitly allows distinct programs with the same defective law to have different completions and gives an oracle extension argument for a closed set of machines.

[inference] **Automatic commutation fails.** Let \(T\) loop and let \(T'\) copy its input and then simulate \(T\). Both programs make zero oracle calls and have zero output mass. Prescribe step thresholds \(1/4\) for \(T\) and \(3/4\) for \(T'\). The closed-set extension applies to these two programs, and their LTF completions have different output probabilities even for the identity preprocessor. This refutes the proposed syntactic identity. The existence of some other embedding for an unmodified LTF prior is a separate question.

[inference] **Repair (a) is available for a designated compiler.** Use syntactically recognizable wrappers with a unique, shorter child. For a wrapper running \(F\) and then binary child \(T\), constrain its step threshold to
\[
\left[
\sum_y \Pr(F^O(x)=y)q_{T,y},\
1-\sum_y \Pr(F^O(x)=y)(1-q_{T,y})
\right],
\]
where \(y\) ranges over valid effective child inputs after canonicalization. For finite feasibility, impose finite-time versions of the mass bounds, including the finitely many query and child-threshold coordinates they involve. At each coordinate the threshold interval is continuous in the relevant parameters and nonempty, since the total truncated output mass is at most one. For any finite family of bounds on a coordinate, the largest truncation suffices. The answer correspondence is \(\{1\}\) below the threshold, \(\{0\}\) above it, and \([0,1]\) at equality. These correspondences have closed graphs and nonempty convex values, so finite-dimensional Kakutani gives finite feasibility. Compactness gives all constraints simultaneously. Taking the truncation limits and inducting on wrapper depth gives ordinary reflectivity. If \(F\) returns one effective input \(y\) almost surely, both bounds equal \(q_{T,y}\). Applying this construction to binary indicator wrappers gives commuting finite-output totalizations for that compiler.

[inference] **Repair (b) uses a uniform totalizer.** For a binary partial program, bisect \([0,1]\) using reflective queries. The nested intervals converge to a threshold in the interval allowed by its raw masses. Independently generate a uniform \(U\in[0,1]\) and return whether \(U\) is below that limiting threshold, stopping once the generated bounds separate them. Equality has probability zero. The resulting bit has the LTF completed law, and a full binary law is preserved.

[inference] For a finite-output program, apply binary completion to each output indicator, with divergence on trials where the original program supplies no valid output. Let the resulting Bernoulli probabilities be \(q_b\). For \(b<n-1\), set \(r_b=\min(q_b,1-\sum_{j<b}r_j)\), and give the last output the residual. Each \(q_b\) can be estimated to any precision by reflective bisection on its full Bernoulli sampler. Finite arithmetic on those approximations and comparison with an independent uniform draw sample \(r\) almost surely. When the original law is full, all its indicators are full, \(q\) equals the original law, and clipping preserves it. With defective raw masses \((0,0,1/2)\), the admissible indicator completions \((1/2,1/2,1/2)\) illustrate the limitation: clipping gives \((1/2,1/2,0)\).

[inference] If \(j\) implements \(f\in\mathcal C_O\), the program at \(W_jp\) reaches the already total child almost surely. Its law is full before the outer totalization. Hence for every history \(h\) and every valid index \(p\),
\[
K_{W_jp}(h)=K_p\bigl(\operatorname{decodeHistory}(f(h.\mathrm{encode}))\bigr),
\qquad
w_{W_jp}=2^{-|W_j|}w_p.
\]
Thus \(\mathrm{emb}(p)=W_jp\) is injective, \(c=2^{-|W_j|}>0\) is uniform over \(p\), and the kernel identity holds also at histories of zero evidence. For any \(\mathcal C_O\)-pure opponent, a base program implements its point-mass law, which totalization preserves exactly. A fair-bit parser terminates almost surely because each unary field ends almost surely and a base tag appears almost surely. Therefore the weights sum to one. All components are full opponent kernels, which are permitted by the semimeasure bound.

### W3. Exact optimality for the repaired prior

[inference] **The game’s posterior is exactly sampleable.** After action \(a\), emit the percept \((b,G.\mathrm{payoff}(a,b))\). A compatible history is one whose rewards agree with the finite rational payoff table. Every compatible history has positive evidence because a covered ordinary computable pure opponent can replay its recorded opponent moves by round number. Incompatible histories have zero evidence. At a compatible history, draw an index from \(w\) and replay the recorded history with its actions fixed. Reject if a percept differs, and repeat until acceptance. Acceptance has probability \(G.\mathrm{evidence}(\xi^O,h)>0\). The accepted index law is exactly its prior weight times its history likelihood, normalized by the evidence. Draw the next \(b\) from this index and report the reward for the requested action. The predictive law of \(b\) is independent of the current action. At incompatible histories, use a fixed percept law. Compatibility is decidable, so the sampler is total almost surely on every input.

[verified: `ltf2016_fulltext.txt` §3.1–§3.4, Assumption 17, Definitions 18–19, Proposition 20, Theorem 22, and Corollary 24; `lean_Task1b2.lean`, `forced_value`, lines 1235–1240] LTF encodes finite percepts with bits and defines optimality at every history. Its stated Theorem 22 uses binary actions and Assumption 17 requires computable discount weights and normalization. Proposition 20 and Corollary 24 concern a lower-semicomputable prior on LTF’s environment class and its completed Bayes mixture. The game’s own value recursion uses `predictReal P h b`, with current reward and continuation coefficients \(1-\delta\) and \(\delta\).

[inference] **The exact posterior environment is in LTF’s class.** Use a complete finite binary prefix code for the percept alphabet and a self-delimiting encoding of the history and current action. At an internal percept-code prefix, repeatedly draw a percept from the exact predictive sampler until its code matches the prefix, then return the next bit. At a positive-probability prefix this is a full bit law, so LTF completion preserves it. At a zero-probability prefix the completed conditional has no effect on any percept’s probability, because the probability of arriving at the prefix is already zero. Multiplying the bit conditionals therefore recovers the exact percept law. This establishes the environment premise of Theorem 22 directly. The argument does not require the program-index weights to be lower semicomputable after identifying duplicate semantic environments, so it makes no such assertion in applying Proposition 20 or Corollary 24.

[inference] **The geometric value and finite-action extension are exact.** For computable \(0<\delta<1\), put \(\gamma_t=\delta^{t-1}\) and \(\Gamma_t=\delta^{t-1}/(1-\delta)\). LTF’s normalized recursion then agrees with the game’s. For an arbitrary finite action set, compute \(N\)-round expectimax values with the first action fixed. The infinite-horizon error is at most \(\delta^N\), since rewards lie in \([0,1]\). The predictive probabilities can be estimated by reflective bisection on the sampler’s full binary indicators. Given two optimal action values \(x,y\), use these approximations and an independent uniform draw to sample a bit of probability \((1+x-y)/2\). Query its machine at threshold \(1/2\). Reflection selects the higher-valued action whenever \(x\ne y\), and either action is a maximizer at equality. A finite tournament therefore returns a Bellman maximizer almost surely. The resulting policy \(\pi^*\) attains the optimal value at every compatible history. Iterating its maximizing recursion for \(N\) rounds leaves a residual of at most \(\delta^N\). At \(\delta=0\), use the same comparisons on immediate expected rewards at each history. This gives `BRClosed` in the project’s value for all the required histories.

[inference] **Arbitrary real discounts.** For any given \(\delta\in[0,1)\), choose a binary expansion and prescribe step thresholds \(0\) or \(1\) on distinct inputs of one bare looping machine. The closed-set extension gives a reflective oracle preserving these prescriptions. Queries at \(1/2\) read the bits with probability one. The value algorithm can now approximate \(\delta\) and search for \(N\) with a certified upper bound on \(\delta^N\) below its desired tolerance. This takes finite time since \(\delta<1\). With this oracle the finite-action proof works unchanged. The ordinary computable-discount case needs no prescribed oracle answers.

### W4. Policy closure, estimation, and reachable tie randomization

[inference] Constant pure policies and \(\mathcal C_O\)-pure policies have almost-surely halting samplers. `forceAction` tests equality with the fixed encoded history and returns the prescribed action there. Every `DetEst` comparator belongs to \(\Pi_O\): estimate the finite cumulative action probabilities with increasing precision and compare them with an independent uniform draw. The comparison halts almost surely because there are finitely many cumulative boundaries, each of which the draw hits with probability zero. Conversely, for any sampler in \(\Pi_O\), \(k\) reflective bisection steps on its full action indicator give a rational midpoint estimate with error at most \(2^{-k}\). Both answers at an exact midpoint tie preserve the true probability inside the retained interval.

[verified: `wyeth2025_fulltext.txt` §8, pp. 21–22, lines 1123–1151] Wyeth’s diagonal constructs a policy in the reflective class that defeats every deterministic candidate selector at its assigned history length. Its claim concerns the class and the diagonal policy.

[inference] **The constructed optimum has no \(\mathcal C_O\) support selector even on its reachable compatible histories.** Suppose \(s\in\mathcal C_O\) chose a positive-mass action at each such history. The pure policy induced by \(s\) stays within those histories, by induction on its compatible paths, and always chooses a Bellman maximizer there. It is therefore optimal at its own reachable compatible histories.

[verified: `lean_Task1b2.lean`, lines 1324–1331 and 1361–1412] The game proof supplies the zero-reward counter path, the positive evidence floor from pure coverage, the evidence-step identity, and a positive minimum reward obtainable by deviating against the counter moves.

[inference] Apply those ingredients to \(s\). The opponent \(G.\mathrm{counterMove}\circ s\) is in \(\mathcal C_O\) by C1 and C2 and has positive prior weight. Along the resulting history sequence \(h_t\), all rewards are zero. The evidences \(e_t\) decrease to \(e_\infty>0\), since this opponent assigns every path prefix likelihood one. Conditional on \(h_t\) and following \(s\), the probability of matching the path through \(h_{t+N}\) is \(e_{t+N}/e_t\). Thus the probability of matching it forever is \(e_\infty/e_t\) and \(V^s_\delta(h_t)\le1-e_\infty/e_t\to0\). At \(h_t\), a one-step deviation against the next counter move has value at least \((1-\delta)r_{\min}e_{t+1}/e_t\), where \(r_{\min}>0\) is the minimum over actions of the best reward against their counter moves. This lower bound tends to \((1-\delta)r_{\min}>0\), contradicting the pure policy’s optimality.

[inference] A `DetEst` estimator for \(\pi^*\) would yield the forbidden selector by maximizing the rational estimates at a fixed precision with \(2^{-k}<1/(2m)\). Some action has mass at least \(1/m\), so the selected action has positive mass. If \(\pi^*\) were point-mass at every reachable compatible history, its sampler would also yield the forbidden selector. On input a compatible history, replay the sampler along its prefixes, returning a fixed default at the first action mismatch and otherwise sampling at the final prefix. Return the default immediately on incompatible inputs. Every call reached before a mismatch is at a reachable compatible history and would have a point-mass law, so this procedure would compute a total deterministic function in \(\mathcal C_O\). Consequently \(\pi^*\) genuinely randomizes at some reachable positive-evidence history, and every supported action there has the same optimal action value.

## 3. W5 verdict and relation to Wyeth and Nachbar

[inference] The break point for the repaired witness is **deterministic probability estimation**. The class closures, exact prior identities, comparator membership, and history-wise exact best response all hold. The direct counter-opponent proof isolates the failure for the constructed optimum. One fixed reflective oracle and its associated priors work for all computable \(\delta\in[0,1)\). For arbitrary real discounts the proven order is
\[
\forall\delta\in[0,1)\ \exists O\ \forall m,n\ge1\
\forall G\in\mathrm{RewardableZeroCounterGame}(m,n),
\]
with \(\xi^O_{m,n}\) fixed for those alphabet sizes and the optimal policy allowed to depend on \(G,\delta\).

[verified: `wyeth2025_fulltext.txt` §8; `lit01_literature_notes.md` §§2–3; `lit16_H5_prior_art.md`, results 1–4] Wyeth already identifies Purity as the failed Nachbar condition in its reflective class and attributes Learnability to a dominant prior and Caution and Symmetry to policy-modification closure. The supplied Nachbar notes already document history-wise best-response requirements.

[inference] The contribution here is a witness for the stronger prior-side requirement. Every \(\mathcal C_O\)-pure opponent has an exact positive-weight component, and every \(\mathcal C_O\) preprocessor induces exact componentwise kernel equality through an injective embedding with a uniform positive weight factor. Policy-modification closure alone gives no such prior identity. The witness also attains exact optimality in the project’s normalized simultaneous-game value. The discount-independent impossibility margin belongs to H5-A.

## 4. Gaps and completion status

1. [inference] This construction leaves \(\exists O\,\forall\delta\in[0,1)\,\forall m,n,G\) unproved. It provides one oracle for all computable discounts and a choice of oracle for each arbitrary real discount.
2. [inference] The wrapper counterexample settles automatic commutation for the syntactic wrapper. Whether an unmodified LTF prior admits some other exact self-dominance embedding remains unresolved here.
3. [verified: `lean_UniversalLSCImpossibility.lean`, `UniversalLSCImpossibilityStatement`; `BATCH5_H5_PAPER_PROOF.md` §§1–3] `CoversLSCOpponents` is a separate premise in the earlier universal-mixture statement. H5-A and H5-B2 require pure coverage and self-dominance. [inference] The full-kernel witness satisfies the H5 requirements and cannot cover defective kernels exactly.
4. [verified: `H5_COMPLETION_CRITERIA.md` §2, lines 41–50] B2 accepts a paper proof with a passing red-team cross-check. The overall `CLOSED` status also requires Lean verification of H5-A, H5-B1, and H5-A′. [inference] The revised paper proof addresses the supplied objections. A post-revision cross-check remains pending.
