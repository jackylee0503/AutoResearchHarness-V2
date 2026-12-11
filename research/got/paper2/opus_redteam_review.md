# Referee Report: *Where Oracles Are Needed for a Computable Grain of Truth* (Paper 2)

**Verdict: NEEDS MAJOR REVISIONS**

The Lean-backed results in Sections 3–4 and Corollary 5.1 are well-posed modulo the statement-accuracy issues below. The only genuinely new paper-proved result is Lemma T / Theorem R1, and its proof as written contains several gaps that invalidate it. All appear repairable.

Numbering note: theorem environments share one counter, so Lemma T is **Lemma 5.3** and Theorem R1 is **Theorem 5.4**. Any external reference to "Lemma 5.4 (Lemma T)" is wrong.

---

## Critical

**C1. Lemma T, "Block comparison": the $a$-branch lower bound is unjustified.**
- The proof claims Player 1 earns "$\ge v-\eta$ per round" with "a minimax-optimal mixed strategy" after the first round of block $(i,a)$.
- (G3) gives only $\mathrm{val}(G)\le v$. Nothing gives $\ge v$, and the paper itself stresses zero-security games in $\GameClass$, where $\mathrm{val}(G)=0$.
- "Minimax-bounding column" is also undefined.
- The bound $(1-d)(R-\eta)+dv-d^L$ is a whole-continuation quantity. It is compared against a block-only upper bound $v+\eta$ with inconsistent normalization.
- *Fix:*
  - In branch $a_i=a$, let $\nu$ play $b^+(a)$ in **every** round of the block. The deviation "play $a$ throughout the block, then $\pi$" earns $\ge(1-d^L)(R-\eta)$ (block-normalized).
  - Exact optimality at each positive-probability block-start history gives $\pi$'s block contribution $\ge (1-d^L)(R-\eta)-d^L$.
  - The $a'$-branch gives $\le (1-d^L)(v+\eta)$.
  - The difference is $\ge (1-d)(\gamma-2\eta)-d^L>0$ when $d^L<\tfrac14(1-d)\gamma$ and $\eta<\gamma/4$.
  - Write the window comparison explicitly as $\sum_{j=s}^{s+L-1} d^{j}\kappa_j(h,a)$ versus the same sum for $a'$.

**C2. Lemma T: the threshold $\varepsilon$ is used for two incompatible roles.**
- $\varepsilon$ is both the trajectory-probability cutoff ("every trajectory of probability at least $\varepsilon$") and the action-probability cutoff.
- Near-purity is established only on trajectories of mass $\ge\varepsilon$. The cycle-start bound $\NV_d^\pi(\xi^O,h_0)\le 2(m-1)\varepsilon+d^N+\eta$ silently ignores low-probability trajectories.
- Their total mass is only bounded by $(mn)^N\varepsilon$, which is not small: $\varepsilon$ is fixed in (b) before $N$ enters.
- *Fix:*
  - Introduce a separate trajectory cutoff $\theta$ with $(mn)^N\theta\le\varepsilon$.
  - Require $e(h_0)\le\eta\,\theta\,\varepsilon$, so that the conditional error on branches $h_a,h_{a'}$ (mass $\ge\theta\varepsilon$) is $\le\eta$.
  - Add $(mn)^N\theta$ to the cycle-start upper bound and re-verify the inequality chain in (a)–(c).
  - Fix the order of constants: $d\to N,L\to\varepsilon\to\theta\to\eta\to t_0$.

**C3. Lemma T: the construction of $\nu$ is not shown to be an $O$-sampler with the stated properties.**
- **(i) Stage cap.** The cap column $q_-$ must cap $\pi$'s *mixed* action at $h$. That requires $\pi(h)$, which an $O$-sampler cannot compute exactly; that is the whole point of $\neg\DetEst$.
  - *Fix:* use reflective-oracle threshold queries to estimate $\pi(h)$ to precision $\eta'$. Tie randomization is harmless here. This yields payoff $\le v+\eta'$. State it as a lemma.
- **(ii) Independence.** The bound $1-\sum_a\pi(a)^2$ requires $\tilde a_i$ to be independent of $a_i$. Under reflective-oracle semantics, identical queries made by $\pi$ and by $\nu$'s simulation of $\pi$ must be answered by independent draws.
  - *Fix:* state the oracle-call semantics explicitly (cf. [FTC15, LTF16]) and verify independence.
- **(iii) Halting.** "$\nu$ halts a.s." needs a short argument: composition of a.s.-halting samplers with finitely many oracle calls per round.

**C4. Lemma T: the merging step is mis-cited and under-specified.**
- [Hut05, Thm 3.19] concerns passive sequence prediction. What is needed is an *on-policy, action-conditioned (chronological)* $K$-step total-variation bound for $P_{\xi^O}$ against $P_\nu$ under $\nu\times\pi$.
- If $\xi^O$ is a semimeasure, the bound must account for the missing mass, because termination counts as zero reward and directly weakens every lower bound "$\ge R-\eta$".
- *Fix:* state and prove a merging lemma:
  - Use $\xi^O\ge w\nu$ to get $\mathbb E_{\nu\times\pi}\sum_t \mathrm{KL}_t\le\ln(1/w)$, with a deficit symbol added to make $\xi^O$ a measure.
  - Apply Pinsker over $K$-step windows, so that $\sum_{t_0}\mathbb E[e_K(h_{t_0})]<\infty$.
  - Apply Markov to obtain $h_0$.
  - Say explicitly whether $\xi^O$ in [LTF16, WHLT25] is a measure or a semimeasure.

**C5. Corollary 5.5 (P2) has no proof but is used as a headline claim.**
- It appears in the abstract ("a single reflective oracle can cover any prescribed countable set"), Table 1 (H5 cell), and Contribution 3.
- "Encodes every $\delta\in S$ via completion cutoffs on a closed family of non-halting machines" is not an argument.
- Unresolved issues:
  - how an $O$-sampler policy *accesses* a non-computable $\delta_k$;
  - which prior $\xi^O$ is used;
  - whether optimality is exact or $\varepsilon$-optimal;
  - whether [WHLT25, App. C] actually contains this.
- *Fix:* either give a proof, or demote to a Remark/Conjecture and remove it from the abstract, Table 1 and Contribution 3.

---

## Major

**M1. The thesis overclaims "exact breaking point" and "single property" (Abstract, §1.1 quote, Table 1, opening of §5).**
- Theorem 4.2 shows $\DetEst_\C$ is *sufficient* for impossibility under $\CoversPure_\C+\SelfDom_\C$.
- No result shows that dropping $\DetEst$ alone, with the same priors and the same optimality notion, restores possibility. The reflective-oracle positive results use different priors $\xi^O$.
- Theorem R1 itself shows that a fixed $O$ fails on uncountably many $\delta$.
- *Fix:* rephrase as "$\DetEst_\C$ is the common sufficient mechanism; necessity is not established." Also remove "unconditional" from the abstract: Corollary 5.1 assumes $\CoversPure_\C\wedge\SelfDom_\C$.

**M2. The proof overview of Theorem 4.2, near-one regime, is arithmetically wrong.**
- From $V_t-F_t(a_t)\le 2m\varepsilon$ and $F_t(a_t)\le\delta V_{t+1}+\eta$, one gets $(1-\delta)S\le\eta+2m\varepsilon$, i.e. $S\le(\eta+2m\varepsilon)/(1-\delta)$.
- That bound degrades as $\delta\to1$. It contradicts a positive lower bound on $V_T$ only for $\delta$ *small*, not "sufficiently close to 1".
- With normalized values the one-step-deviation argument cannot give a $\delta$-uniform margin, so the Lean proof must use something else (e.g., multi-step deviations).
- *Fix:*
  - Fix the normalization (normalized vs. unnormalized $V_t$, and where the $(1-\delta)$ factors sit).
  - Describe the argument actually checked in Lean.
  - State the order of constants: $\delta_1$ is chosen by the near-one argument *before* $\varepsilon_0$.

**M3. Theorems 3.3/3.4: measure kernel vs. measure prior.**
- §2 defines "measure prior" as requiring both measure kernels and $\sum_i w_i=1$.
- Theorem 3.3 asserts only that the components are measure kernels. Theorem 3.4 says "every measure prior".
- *Fix:*
  - Report the exact Lean predicate (IsMeasureKernel vs. IsMeasurePrior) for both theorems and align the text.
  - Note that conditional predictions $\Ev(P,hb)/\Ev(P,h)$ are invariant under rescaling $w$, so Theorem 3.3 can be upgraded to $\sum w_i=1$ at no cost; rescaling preserves $\CoversPure$ and $\SelfDom$.
  - If Theorem 3.4's Lean hypothesis is the weaker IsMeasureKernel, the paper *understates* the result.
- Separately, "refute this hypothesis completely" (§3.3) conflicts with Open Problem 1 (H4-c is open). Delete "completely".

**M4. Proposition 3.1 and Table 1 misstate the scope of H1.**
- Proposition 3.1 shows that adjunction-universal machines *satisfy* fixed-prefix compilation. That is not the same as "H1 unnecessary".
- [WSH13] shows that different universality notions give non-equivalent priors. Machines that are universal in weaker senses are not covered.
- "Unnecessary" is earned only via Theorem 3.2 (SelfDom), which replaces machines entirely.
- *Fix:* rewrite the H1 cell and the Proposition 3.1 commentary accordingly, and define "prefix-compiled" in this paper.

**M5. Theorem 4.2 is vacuous for uncountable $\C$.**
- $\CoversPure_\C$ assigns distinct indices with positive weight to distinct $g\in\C(\Hist,[n])$. Since $\sum w_i\le1$, this forces $\C(\Hist,[n])$ to be countable.
- So for, e.g., $\C=$ all total functions (which satisfies C1–C5), the theorem is vacuous.
- *Fix:* add a remark that the theorem is non-vacuous only for countable $\C$, give $\C_X$ as the canonical instance, and connect this to why randomized oracles escape.

**M6. Lemma T and Theorem R1 statements omit hypotheses.**
- Lemma 5.3 depends on the running-text objects $G$, $O$, $\xi^O$, $w>0$, coverage "with exact law", and $g$.
- Put all hypotheses in the statement. The proof only needs that $\pi$ is an a.s.-halting $O$-sampler, so that the $\nu$ simulating it is covered.
- Clarify that exact optimality (Definition 2.6) is against *all* policies $\rho$. The phrase "$\rho$ belongs to $\Pi_O$" in the cycle-start step is unnecessary.
- Note the convention $0^0=1$ in $W_{h,a}$.

**M7. Theorem R1 scope and novelty (§5.2 note, §7).**
- R1 concerns *exact* history-wise optimality under stochastic-sampler-covering priors.
- [LTF16, WHLT25] largely concern Bayes-optimal and $\varepsilon$-optimal/asymptotic notions with estimable (or computable) discounting. "Countability is essential for any fixed $O$" should be restricted to the exact notion.
- Acknowledge the cardinality heuristic: countably many policies, each "tuned" to $\delta$. The content of Lemma T is ruling out $\delta$-robust exact optimality via $F\not\equiv0$; say so.
- Verify that LTF16's discount assumption is indeed computability/estimability as claimed.

**M8. Citations must be verified and some characterizations softened.**
- Pinpoint citations to check: [Nac97, Prop. 5], [Nac97, Rem. 7], [WHLT25, Thm 9], [WHLT25, Sec. 8], [WHLT25, App. C], [WSH13, Def. 2], [Hut05, Thm 3.19] (see C4).
- Specific concerns:
  - The "myopic players" attribution to Nachbar 1997 needs a page or section reference.
  - Norman 2022 is primarily a *possibility* result. "Characterized belief-class obstructions … with $\delta$-dependent margins" needs a precise pointer or rewording.
  - [Lei16] as the source of "ex-ante possible" needs a theorem reference.
  - [Kus26] (arXiv 2611.14454) must be confirmed to exist.
  - Nor22 needs an article number or pages.

**M9. Undefined notions.**
- "Covers every conditional l.s.c. kernel" (Theorems 3.2, 4.1) is never defined. Say whether it means exact-law coverage, as in $\CoversPure$, or dominance.
- $\C_O$ for a *randomized* reflective oracle (Open Problem 6) is undefined, since $\C_X$ is defined only for deterministic $X$.
- "Non-deterministic tie-breaking" (after Proposition 5.2) should be "randomized".

**M10. Lean honesty and transparency (§6, Table 2).**
- **Intervention 2.** It says "two lines in `eval_measure` were repaired". If `eval_measure` is a *definition*, a manual edit can change semantics.
  - State whether the locked statement hash and all definitions in its closure are byte-identical to the originally gate-verified version, and that the comparator checked this.
- **Intervention 1.** The node blueprint had an $n\ge3$ hypothesis. State whether the assembled statement was re-locked without it, and that the final locked statement is exactly Theorem 4.1 as printed.
- **Internal identifiers.**
  - Leaked internal identifiers (`got-batch*/P*/root.lean`, `Task1aStatement (target)`, `Task3A.lean`, `harness replay`, `gate verify-root`) should become stable `Library/` declarations with proving-theorem names, not "statement"/"target" defs.
  - State whether the batch roots are among the "94 library modules" audited.
- **Versions and tooling.**
  - "Mathlib (v4.36.0)" is not a Mathlib version; give the commit hash and the `lean-toolchain`.
  - `lake comparator --paranoid` is not a standard Lake command; name the tool, give its version, and say what it checks.
- **Mappings.** State the mapping `RewardableZeroCounterGame` ↔ (G1)–(G4). Explain `FiniteSemimeasurePrior` ("finite" mass vs. finite index set), which conflicts with "countable".

**M11. Table 1 caption contradicts the table.** The caption says all core cells are "decided", while the H5 row is "PARTIAL" and depends on unproved C5. Fix one or the other.

---

## Minor / Polish

1. **Notation clashes.**
   - $c$ is used for the counter map, $\SelfDom$'s constant, $c_f$, and the coefficients $c_j(h,a)$. Rename the coefficients to $\kappa_j$.
   - $g$ is the security level (Theorem 3.4), the coverage function (Definition 2.3), and $\min_a\max_r u(r,c(a))$ (§5.2).
   - $q$ is a row strategy, an l.s.c. approximator, and $q_-$.
   - $\Delta(O)$ clashes with the simplex $\Delta([m])$.
   - $\pi(h)$ denotes both a distribution and a history mass; write $\bar\pi(h)$ for the mass.
2. **Definition 2.1.** Explain the omitted (C4). Also, `\item[(C5)]` is not bold while the auto-labels are; use `label=\textbf{(C\arabic*)}` with `start=5` or a bold manual label.
3. **§2, Purity.** "Immediately implies" should be replaced by the two-line argument: take $k$ with $2^{-k}\le 1/(4m)$, then $\arg\max_a \mathrm{approx}(h,a,k)$, using closure under finite argmax.
4. **Theorem titles.** Titles such as "Lemma 5.3 (Lemma T: …)" duplicate the label. Use "(Discount sensitivity of exact ties)" and refer to it as "Lemma T" in prose if desired.
5. **§4 after Theorem 4.1.** "Use computability exclusively through the four closure axioms" holds only for the impossibility part *given* the prior. Constructing $\xi_{\mathrm{lsc}}$ uses enumeration.
6. **Lemma T conclusion.** "Isolated in $(-1,1)$" should read "discrete in $(-1,1)$ (it may accumulate at $1$)". This justifies finiteness only on compacta of $[0,1)$, which is what is claimed.
7. **Appendix A Unicode.** ∀, ℕ, →, ×, ρ, δ, ε are fine with DejaVu Sans Mono. The Latin Modern Mono fallback lacks several of these, and XeLaTeX drops missing glyphs silently. Enforce DejaVu or add `\newunicodechar` fallbacks, and check the log for "Missing character".
8. **Tables.** In Table 2, "H1·H2" should be "H1, H2". Prefer `\lean{...}` line breaks or `\allowbreak` in the 0.34-width column to avoid overfull boxes on long identifiers. Check `.log` for overfull `\hbox` in both tables and in the 85-column verbatim lines.
9. **Theorem 3.2 sharpness.** Say "a non-computable exact Bayes-optimal policy exists" and indicate whether *no* computable one exists (as implied).
10. **Abstract.** It is too long for an AMS preprint (~280 words); cut the Lean module counts.
11. **§1.** "Limit-computable ($\Delta^0_2$) agents" should be attributed to [WHLT25] only.
12. **Bibliography.**
    - Use title case consistently.
    - [FTC15]: check the page range.
    - [Lee26a]: add an arXiv number when available.
13. **Lemma T (a).** Also state that $d=0$ needs $0^0=1$ in $W_{h,a}$, and that the $d=0$ block comparison uses only $\kappa_s$ at the block offset $s$.