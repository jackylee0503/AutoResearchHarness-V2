# Reflective-oracle grain-of-truth line and 2023–2026 work on computable/embedded agents learning each other

Research date: 2026-12-03. Scope: what the reflective-oracle papers prove and leave open, and whether any 2023–2026 work already covers the project's target: an oracle-free, δ-independent ε̄ impossibility for computable policies under a fixed l.s.c. semimeasure mixture prior over computable opponents in antagonistic 2x2 repeated games.

Evidence labels: **[verified from full text]** means I read the arXiv/author PDF text this session (extracted with pypdf, so formula typesetting is lossy). **[from abstract/secondary]** means abstract only or someone else's description. **[unverified]** means not checked. **[inference]** means my own reasoning, not a claim made by any source.

Local full-text copies (this session's scratchpad; may be cleared): `/private/tmp/claude-501/-Users-ljyai-Desktop-RSI-is-REAL/72fb0c2c-994d-4053-a347-e18631eca1c9/scratchpad/pdfs/` (1609.05058, 2508.16245, got_cw [2024-09-11 author version], 2511.22226, 2611.14454, 2512.17086, 2505.17882, 1611.08944 [Leike thesis], fst15, norman, 2307.05068, 2603.18563).

Relation to existing project notes (`GrainOfTruth/research/literature/01, 03, 05`): I re-checked the LTF16 and Wyeth 2025 claims in 01 §8–9 and 03 §0 against the full text. They are accurate. The new material is under Q1 (role of discounting, the oracle-free remarks, FST15), Q3 (2025–2026 papers not in the project notes) and Q4 (Leike thesis Thm 6.17 / 5.13 and Norman 2022's reading of how ε depends on δ in Nachbar 2005).

---

## Q1. What exactly do Leike–Taylor–Fallenstein 2016 (LTF16), Fallenstein–Taylor–Christiano 2015 (FTC15) and Fallenstein–Soares–Taylor 2015 (FST15) prove, and what do they leave open?

### Takeaway
LTF16 proves possibility only **relative to a reflective oracle**:
- Bayes-optimal policies for any l.s.c. prior over the class M^O_refl are reflective-oracle-computable (Cor 24).
- With a limit-computable oracle (Thm 6), Thompson-sampling agents converge in probability to ε-best responses in any computable multi-agent environment (Cor 29).

Discounting enters only through a computable, summable γ with normalised values. The ε in the convergence results is arbitrary and approached asymptotically. It is not a fixed gap.

None of the three papers proves or conjectures anything about computable (oracle-free) agents being unable to be ε-optimal. The only oracle-free remarks are:
- reflective oracles are not computable (stated without proof);
- deterministic optimal policies are "typically not" reflective-oracle-computable;
- a computable reflective oracle exists for machines of bounded length and time (FTC15, cited in FST15).

### Cited findings
**LTF16 (arXiv:1609.05058, UAI 2016)** [verified from full text]
- **Class M.** Probabilistic Turing machines induce semimeasures whose *conditionals* are l.s.c. LTF16 notes that this M "is a proper subset of the set of all lower semicomputable semimeasures because ... there are some lower semicomputable semimeasures whose conditional is not lower semicomputable [LH15c, Thm. 6]" (§2.1). This matters because the project's "l.s.c. semimeasure" class is the larger joint-l.s.c. class. — [LTF16](https://arxiv.org/abs/1609.05058)
- **Completion and the class.** The oracle O "completes" each λ^O_T into a measure by binary search on the threshold p ("arbitrarily assigning the non-halting probability mass"). M^O_refl := {λ̄^O_T1, λ̄^O_T2, ...} is the class of all environments computable on a pTM with reflective oracle O, "completed from semimeasures to measures using O" (§3.2). The prior w ∈ ΔM^O_refl is l.s.c. Footnote 2: the 2^{−K(T)} prior is only a semidistribution, and "This turns out to be unimportant". — [LTF16](https://arxiv.org/abs/1609.05058)
- **Assumption 17.** (a) rewards in [0,1]; (b) finite A and E; (c) "The discount function γ and the discount normalization factor Γ are computable." Discounting must be summable (Σγ_t < ∞). Values are normalised by 1/Γ_t (Def 18). Effective horizon: H_t(ε) := min{k | Γ_{t+k}/Γ_t ≤ ε}. — [LTF16](https://arxiv.org/abs/1609.05058)
- **Theorem 6.** "There is a limit computable reflective oracle." It is proved by searching k-partial oracles. Lemma 12 "only holds because we use semimeasures whose conditionals are lower semicomputable". — [LTF16](https://arxiv.org/abs/1609.05058)
- **Corollary 7 and the remark after it.** Reflective oracles are not halting oracles. Then: "A similar argument can also be used to show that reflective oracles are not computable." This is stated without proof. — [LTF16](https://arxiv.org/abs/1609.05058)
- **Theorem 22** (Optimal Policies are Oracle Computable). "For every ν ∈ M^O_refl, there is a ν-optimal (stochastic) policy π*_ν that is reflective-oracle-computable."
  - Right after: "even though deterministic optimal policies always exist, those policies are typically not reflective-oracle-computable."
  - The section states the result "was previously stated but not proved in [FST15, Alg. 6]" and "contrasts results on arbitrary semicomputable environments where optimal policies are not limit computable [LH15b, Sec. 4]".
  - Proof: build T with λ^O_T(1|æ) = (V*(α) − V*(β) + 1)/2 and act on O(T, æ, 1/2). "if V*_ν(æ<tα) = V*_ν(æ<tβ), then both actions are optimal ... (This is the case where the oracle may randomize.)"
  - Lemma 23 uses the computability of Γ to bracket V* from above and below.
  
  — [LTF16](https://arxiv.org/abs/1609.05058)
- **Corollary 24** (Solution to the Grain of Truth Problem). "For every lower semicomputable prior w ∈ ΔM^O_refl the Bayes-optimal policy π*_ξ is reflective-oracle-computable." — [LTF16](https://arxiv.org/abs/1609.05058)
- **Theorem 25 / Corollary 26.** In any reflective-oracle-computable multi-agent environment, mutually optimal policies exist and are reflective-oracle-computable. They form a subgame perfect Nash equilibrium. For computable environments they are limit computable. — [LTF16](https://arxiv.org/abs/1609.05058)
- **Example 27** (matching pennies with dogmatic priors). Bayes-optimal agents may follow (ααβ)^∞ and α^∞ forever and never reach an ε-Nash equilibrium. So "without additional assumptions on the prior, we cannot prove any meaningful convergence result about Bayesian agents acting in an unknown multi-agent environment." — [LTF16](https://arxiv.org/abs/1609.05058)
- **Theorem 28** (Convergence to Equilibrium). If the policies are reflective-oracle-computable and asymptotically optimal in mean in M^O_refl, then "for all ε > 0 ... the σ^{π1:n}-probability that the policy πi is an ε-best response converges to 1 as t → ∞."
  - **Corollary 29:** the same holds with limit-computable policies in any computable multi-agent environment, via Thompson sampling [LLOH16, Thm 4].
  - The ε-best response is defined as V*_σi(æ) − V^πi_σi(æ) < ε on the realised history. "the agents typically do not learn to predict off-policy". 
  
  — [LTF16](https://arxiv.org/abs/1609.05058)
- **Discussion (§5).** "Our solution to the grain of truth problem is purely theoretical. However, Theorem 6 shows that our class M^O_refl allows for computable approximations." The introduction says limit computability "is important because it allows our result to be computationally approximated". — [LTF16](https://arxiv.org/abs/1609.05058)
- **Impossibility literature.** LTF16 only cites Nachbar 1997/2005 and Foster–Young 2001 ("identify properties that cannot be simultaneously satisfied"). The explicit "violates Purity" argument first appears in Leike's thesis §7.6 and is repeated in Wyeth 2025 §8. — [LTF16](https://arxiv.org/abs/1609.05058); [Leike 2016 thesis](https://arxiv.org/abs/1611.08944)

**FTC15, "Reflective Oracles: A Foundation for Classical Game Theory" (arXiv:1508.04145)** [from project notes 01 §7, previously verified there]
- Defines the reflective oracle with randomisation allowed at equality (Def 2.2) and proves existence non-constructively via Kakutani/Fan (Thm 2.3).
- Thm 4.1: a profile is Nash iff O is reflective on the n queries (E_i, 1/2).
- No computability theorem. — [FTC15](https://arxiv.org/abs/1508.04145)

**FST15, "Reflective Variants of Solomonoff Induction and AIXI" (AGI 2015, LNAI 9205:60–69)** [verified from full text, MIRI PDF]
- Motivation: "AIXI cannot accurately model game-theoretic scenarios in which its opponent is another instance of AIXI". Also: "a Solomonoff inductor predicting according to a distribution over all computable hypotheses is not itself computable; ... This is also true of computable approximations of AIXI, such as AIXItl." — [FST15](https://intelligence.org/files/ReflectiveSolomonoffAIXI.pdf)
- Discounting is exponential: "Total reward is computed using an exponential discount factor 0<γ<1. We multiply by 1−γ". Reflective AIμ (Alg. 5) asks the oracle whether the flip-encoded value difference exceeds 1/2. "if the expectations are equal, the oracle may behave randomly". Alg. 6 is reflective Solomonoff induction by rejection sampling. No theorem is proved about AIXI's optimality (LTF16 later supplies the proof). — [FST15](https://intelligence.org/files/ReflectiveSolomonoffAIXI.pdf)
- §5 Conclusions: "Realistic models of artificial reasoners must dispense with this guarantee of logical omniscience ... Such limitations are not captured by models of reflective AIXI."
  - They point to a bounded route: "it is possible to define a computable version of reflective oracles, defined only on the set of probabilistic oracles machines whose length is ≤ l and which are guaranteed to halt within a time bound t; this appears to be exactly what is needed to translate our reflective variant of AIXI into a reflective, computable variant of AIXItl."
  - This is the only oracle-free direction any of the three papers suggests. It concerns bounded machine classes, not all computable opponents.
  
  — [FST15](https://intelligence.org/files/ReflectiveSolomonoffAIXI.pdf)

### Inferences
- [inference] The δ (discount) dependence in LTF16 is benign. Any computable summable γ works, and ε in Thm 28 and Cor 29 is quantified "for all ε > 0" as an asymptotic target. LTF16 therefore says nothing for or against a *fixed* gap ε̄ that is uniform in δ.
- [inference] LTF16 has two ingredients: (i) completing semimeasures to measures with the oracle, and (ii) randomising at ties. These are exactly the levers a computable agent lacks. FTC15/FST15/LTF16 never state an impossibility for the computable case. The nearest such statement is LH15's "No AIXI is computable" (single agent; see Q4).
- [inference] LTF16's class M (l.s.c. *conditionals*) is strictly smaller than the l.s.c.-joint semimeasures. If the project's prior is "l.s.c. semimeasure mixture" in the joint sense, then even the oracle construction does not literally apply to that class, because Lemma 12 needs l.s.c. conditionals.

### Gaps
- The UAI 2016 proceedings numbering is still not cross-checked against arXiv v1. The project notes already flag that Wyeth's "[LTF16, Cor.20]" corresponds to arXiv Cor 29.
- I did not re-read FTC15 Appendix B, which holds the computable bounded reflective oracle that FST15 refers to. Its exact statement is [unverified] here.

---

## Q2. Wyeth, Hutter, Leike & Taylor 2025: exact paper, theorems, open problems, and what it says about semimeasures, normalisation, Thompson sampling and computable agents

### Takeaway
The paper is arXiv:2508.16245 v1 (22 Aug 2025, 42 pp., cs.GT). It is still only v1 on arXiv, and the author's site lists it as "Preprint". It is a journal-style expansion of LTF16.

Its open items are:
- the "(Un)normalized weights w" paragraph in §9: Thompson sampling with merely l.s.c. weights; "unclear whether the individually completed weights would still sum to 1";
- footnote 11: direct normalisation "is not even l.s.c.";
- §11 Future work: centrality and uniqueness of reflective oracles, the link to self-prediction, the computability of reflective oracles, and whether ∩_O P^O_refl contains anything beyond estimable measures.

It says computability is used "only as a conceptual tool". It does not address oracle-free computable agents or any fixed-ε impossibility.

### Cited findings
- **Identity and versions.**
  - arXiv:2508.16245v1, "Limit-Computable Grains of Truth for Arbitrary Computable Extensive-Form (Un)Known Games", by Cole Wyeth, Marcus Hutter, Jan Leike, Jessica Taylor (author block dated "September 2024"). The arXiv API showed only v1 as of 2026-12-03. — [arXiv API / abs](https://arxiv.org/abs/2508.16245) [verified]
  - An earlier 46-page author version dated "September 11, 2024" is at colewyeth.com/GOT_paper.pdf, with a different abstract ("Bayes-optimal agents may fail to act optimally even asymptotically"). — [colewyeth.com PDF](https://colewyeth.com/GOT_paper.pdf) [verified]
  - The publications page lists it as "Preprint available here". — [colewyeth.com publications](https://colewyeth.com/publications.html) [verified]
- **LessWrong/AF linkpost** by Cole Wyeth (26 Aug 2025). New results relative to LTF16: an application to Self-AIXI, and non-binary or typed reflective oracles. Erratum: "The proof of Theorem 45 should not say 'with O-access.'" No comments. — [LessWrong post](https://www.lesswrong.com/posts/PuGxDb27xhRPBPbiv/new-paper-on-reflective-oracles-and-grain-of-truth-problem) [from fetched page summary; non-peer-reviewed]
- **Abstract** (v1): "While these results use computability theory only as a conceptual tool to solve a classic game theory problem, we show that our solution can naturally be computationally approximated arbitrarily closely." — [arXiv:2508.16245](https://arxiv.org/abs/2508.16245) [verified]
- **§3, "Note on computability":** "The vast majority of strategies do not satisfy any reasonable computability standards." — [arXiv:2508.16245](https://arxiv.org/abs/2508.16245) [verified]
- **§6, discount assumption.** "We assume that both γ_t and Γ_t are estimable. This is true in the most common cases that γ_t = γ^t for a constant rational γ ∈ (0, 1) or γ = 1 until some finite horizon ... Our assumption is stronger than estimability of γ_t which would only make Γ_t l.s.c."
  - Then, on Theorem 18: "It would be natural to guess that since the values for each action are O-estimable, one can simply compute them to sufficient precision and choose the best. However, this does not deal with ties between action values. Instead we need to take advantage of O access again."
  
  — [arXiv:2508.16245](https://arxiv.org/abs/2508.16245) [verified]
- **§7, matching pennies.** "When discounting is geometric with discount factor γ close to 0, this means they will approximately play the (only) Nash" equilibrium (text around p. 21). — [arXiv:2508.16245](https://arxiv.org/abs/2508.16245) [verified, partial line]
- **§8, Impossibility Results** (verbatim core). The Nachbar conditions are "Learnability; Caution and Symmetry; Purity: There is an ε > 0 such that for any stochastic policy π ∈ P there is a deterministic policy π′ ∈ P such that if π′(æ<t) = a, then π(a|æ<t) > ε; Consistency: Each agent always has an ε-best response available in P."
  - "our class P^O_refl avoids this impossibility result because it violates the purity condition".
  - On Foster–Young: "the oracle has enough influence on the exact values in the Bayesian mixture that the values of two actions in matching pennies can be made exactly equal."
  - The stated assumptions are "no agent has a weakly dominant action and the pure action maxmin reward is strictly less then the minmax reward".
  
  — [arXiv:2508.16245 §8](https://arxiv.org/abs/2508.16245) [verified]
- **§9, Thompson sampling and the semimeasure-weight issue** (verbatim): "If we only assume that the weights are lower semicomputable semimeasures, there is a chance that sampling from them fails. This means that the infinite loop may get stuck after finitely many iterations. It seems that Thompson sampling is not rO-computable (because it is not a contextual probability measure) without stronger assumptions on w, for instance O-estimability."
  - **Theorem 26** (Thompson sampling computability): "For estimable Γ_t and normalized estimable prior w over M^O_refl, π_TS over M^O_refl is rO-computable."
  - **"(Un)normalized weights w."** "Recall that all normalized l.s.c. w are also estimable. Given that we generally assume in this paper that the weights are at least l.s.c., Theorem 26 only relies on the weights summing to one; without this requirement, Thompson sampling would sometimes fail to sample an environment and its behavior is under-specified! Generalizing to l.s.c. weights, it is natural to try to use the reflective oracle to somehow complete Thompson sampling. We could try to complete π_TS's environment mixture ξ. Unfortunately this would not explicitly complete the weights which Thompson sampling needs access to; π_TS requires not a dominant environment but explicit coefficients. The reflective oracle could be used to directly complete each weight from an oracle pTM generating it (in the sense of outputting 1 with probability w(ρ|æ<t) and otherwise failing to halt) but it is unclear whether the individually completed weights would still sum to 1."
  - **Footnote 11:** "Really, what we would like to do is divide ξ by Σ_ρ w(ρ) to normalize directly, but this is not even l.s.c."
  
  — [arXiv:2508.16245 §9](https://arxiv.org/abs/2508.16245) [verified]
- **Footnote 9** (§7, iterative completion in the dominant policy ζ): "This iterative completion is reminiscent of Solomonoff normalization [HQC24, Sec.2.8.2], but may not preserve the ratios of conditionals."
  - **Footnote 8:** when w_π is estimable the conditionals are O-sampled, "Their proof [FST15] does not extend to l.s.c. w_π."
  
  — [arXiv:2508.16245](https://arxiv.org/abs/2508.16245) [verified]
- **Theorem 27** (limit-computable convergence to equilibrium, cited as "[LTF16, Cor.20]") restates LTF16 Cor 29. **Theorem 28:** "Δ1 ⊂ M^O_refl ⊂ Δ2 ... contains all (joint) estimable (normalized) environments ... and is contained in the class of measures with limit-computable conditionals." — [arXiv:2508.16245](https://arxiv.org/abs/2508.16245) [verified]
- **§11 Conclusion.** It is "hard to see how the (critical) assumption that all players use the same reflective oracle can be justified."
  - Future work (verbatim): "It would be interesting to determine the degree of centrality and uniqueness of reflective oracles (and the corresponding P^O_refl) among the solutions to the grain of truth problem, and to study in general the connection between the grain of truth problem and self-prediction. Another fascinating research direction is to clarify the computability properties of reflective oracles; we know that there exist limit-computable reflective oracles, but not all reflective oracles are limit-computable because any measure is computable with respect to some reflective oracle (see Appendix C). ... are any other measures in the intersection ∩_O P^O_refl?"
  
  — [arXiv:2508.16245 §11](https://arxiv.org/abs/2508.16245) [verified]

### Inferences
- [inference] The "§9 open problem" is a paragraph inside §9, not a labelled "Open Problem". It concerns *Thompson sampling with unnormalised (semimeasure) prior weights under a reflective oracle*. It is not about Bayes-optimality of computable policies. It nonetheless shows the authors know that semimeasure (unnormalised) weights break their machinery even with an oracle. That strengthens the claim that the oracle-free semimeasure case is not covered.
- [inference] The future-work question about ∩_O P^O_refl is the nearest the paper comes to the oracle-free case. Strategies lying in *every* reflective class are "oracle-robust". The paper only knows that estimable measures lie there. It does not ask whether Bayes-optimal strategies can be computable.

### Gaps
- No journal version of 2508.16245 could be identified as of 2026-12. The Wyeth–Hutter embeddedness paper's reference list says "(under review) 2025" ([arXiv:2505.17882](https://arxiv.org/abs/2505.17882)), and the venue was not found.
- I did not re-verify Appendix C ("any measure is computable with respect to some reflective oracle") or Theorem 45.

---

## Q3. Other 2023–2026 work on computable/embedded agents learning each other (Hutter lab, Google Paradigms of Intelligence, MIRI/AF, economics)

### Takeaway
2023–2026 work divides into two camps. Neither camp contains an oracle-free impossibility with a fixed, δ-independent ε̄ for computable policies under semimeasure priors.
- **Oracle-based possibility results.** MUPI (Meulemans et al. 2025/26) introduces a new "RUI" oracle. Kusum 2026 studies reflective Solomonoff induction.
- **Positive results that relax rationality or on-path requirements.** These include:
  - Oesterheld–Demski–Conitzer 2023 (BRIAs);
  - Norman 2022 (optimizing learnability);
  - Kang 2026 (posterior sampling, on-path);
  - Kim–Lee 2026 (AIQI);
  - Kosoy's infra-Bayesian posts.

MUPI says explicitly that its agents are incomputable and that computable approximations "will likely violate the grain-of-truth property". That is an informal acknowledgement, not a theorem.

### Cited findings
**Meulemans, Nasser, …, Hutter, …, Agüera y Arcas, "Embedded Universal Predictive Intelligence (MUPI)", arXiv:2511.22226 (v1 Nov 2025, v3 Aug 2026, 202 pp.)** [verified from full text, targeted sections]
- MUPI builds on reflective oracles and a new **Reflective Universal Inductor (RUI) oracle**: "we show that our embedded universal agents satisfy the grain-of-truth property and hence are consistent under mutual prediction". — [arXiv:2511.22226](https://arxiv.org/abs/2511.22226)
- Critique of the reflective-oracle (RO) mixture: "when oracle machine T^O does not halt on input x, the reflective oracle is allowed to redistribute this non-halting probability arbitrarily ... non-halting oracle machines contribute arbitrary output probabilities to the mixture ... In contrast to reflective oracles, the RUI excludes non-halting probability mass from its mixture distribution". — [arXiv:2511.22226 §5](https://arxiv.org/abs/2511.22226)
- Costs of RUI: "(i) ... all Bayesian agents using the RUI-oracle use the same prior ... (ii) Bayesian agents using RUI oracles are only allowed to make a bounded number of oracle calls for each executed action ... it makes optimal infinite-horizon planning impossible. Thus, we can only formalize k-step optimal planning". — [arXiv:2511.22226 §5](https://arxiv.org/abs/2511.22226)
- On the earlier literature: "Catt et al. (2023) did not prove whether their proposed mixture policy ζ does in fact dominate π_S, making it still an open problem in the field to construct a model class M_pol and corresponding mixture policy ζ satisfying the grain-of-truth property" (Self-AIXI). On JAIXI (Wyeth–Hutter 2025): "the resulting JAIXI agent is not itself lower semicomputable. This implies that the agent's own behavior lies outside its hypothesis class, thus violating the grain-of-truth property." — [arXiv:2511.22226 §2](https://arxiv.org/abs/2511.22226)
- Limitations (§6.6, verbatim): "our theoretical agents, the Embedded AIXI agents, are incomputable. Furthermore, to satisfy the grain-of-truth property, they must consider a hypothesis class over incomputable oracle machines. Any practical approximation using computational devices, such as neural sequence models, will likely violate the grain-of-truth property." And: "a crucial assumption ... in both the framework of reflective oracles and our RUI is that all agents utilize the same oracle." — [arXiv:2511.22226 §6.6](https://arxiv.org/abs/2511.22226)
- Companion paper: Meulemans et al., "A game theory for foundation models shows new paths to rational cooperation through similarity inference", arXiv:2608.03958 (Aug 2026, 75 pp.). It introduces "embedded Bayesian agent" and "embedded equilibrium". The paper is empirical plus theoretical, on social dilemmas. — [arXiv:2608.03958](https://arxiv.org/abs/2608.03958) [from abstract]

**Damini Kusum, "Solomonoff Induction with Reflective Oracles", arXiv:2611.14454 (10 Nov 2026)** [verified: abstract + intro grep]
- Prediction only, single agent. The reflective Solomonoff predictor "succeeds against computable predictive strategies that specify only part of the data-generating process"; it adds weighted unbiasedness and calibration.
- The intro restates the obstruction for deterministic oracles: "An optimal lower A-semicomputable semimeasure has conditional probabilities that are limit computable relative to A, but not A-computable" (and likewise after the jump A′).
- It uses Wyeth et al.'s Thm 20 for the optimal predictor. No game or computable-agent impossibility. — [arXiv:2611.14454](https://arxiv.org/abs/2611.14454)

**Wyeth & Hutter 2025, "Formalizing Embeddedness Failures in Universal Artificial Intelligence", arXiv:2505.17882** [from abstract + theorem grep]
- Theorems 6–7 give "adversarial non-convergence" of the joint universal distribution ξ_U on incomputable sequences. Single agent; no game impossibility. Venue: ILIAD 2 (provisionally accepted) per the author's site. — [arXiv:2505.17882](https://arxiv.org/abs/2505.17882); [colewyeth.com](https://colewyeth.com/publications.html)

**Wyeth & Hutter 2025, "Value Under Ignorance in Universal Artificial Intelligence", arXiv:2512.17086 (AGI 2025)** [verified, targeted]
- This paper bears on how "Bayes-optimal under a semimeasure" should be defined. It treats semimeasure loss as either "death" or "total ignorance" (Choquet integrals). Thm 11 recovers the standard recursive value as a Choquet integral. Thm 16 gives l.s.c. of V when u is l.s.c. and continuous.
- "Note on Choquet integral form": under the death interpretation with negative rewards, the value "may not be l.s.c. otherwise".
- Relevance [inference]: the project's definition of ε-Bayes-optimality w.r.t. a semimeasure mixture should state which interpretation of the missing mass it uses (the recursive value with no reward on missing mass, as in LH15). — [arXiv:2512.17086](https://arxiv.org/abs/2512.17086)

**Kim & Lee, "A Model-Free Universal AI" (AIQI), arXiv:2602.23242, UAI 2026** [from abstract]
- "Under a grain of truth condition, we prove that AIQI is strong asymptotically ε-optimal and asymptotically ε-Bayes-optimal." Single agent; the grain of truth is assumed, not constructed. — [arXiv:2602.23242](https://arxiv.org/abs/2602.23242)

**Oesterheld, Demski & Conitzer, "A Theory of Bounded Inductive Rationality", TARK 2023 (EPTCS 379:421–440), arXiv:2307.05068** [verified, targeted]
- This is a logical-induction-style, *computable* rationality notion (BRIAs test efficiently computable hypotheses infinitely often).
- Thm 5 (Folk theorem): any strictly individually rational correlated profile can be approximated by BRIAs. Conversely, each gets at least its pure maxmin.
- The criterion is "myopic ... unrelated to the folk theorems for repeated games". An open question is listed: "Do the frequencies with which BRIAs play the given pure strategies of a game converge to mixed Nash and correlated equilibria?"
- This is not a Bayesian grain-of-truth framework and has no discounted ε-optimality. — [arXiv:2307.05068](https://arxiv.org/abs/2307.05068)

**Norman, "The Possibility of Bayesian Learning in Repeated Games", Games and Economic Behavior (2022; WP dated 16 Sep 2022)** [verified from WP full text]
- It replaces Nachbar's learnability with "optimizing learnability" and gets positive results for coordination games. Prop 1 (class MM*, which contains matching pennies and RPS): impossibility only for discount factors below some λ̄. The paper notes "Proposition 1 would not hold for the general discount factor in Nachbar's class MM result."
- Corollary 1 (class MM, fully mixed ε-optimal profiles): "For any λ1, λ2 ∈ [0, 1) there is an ε > 0 such that ..." [ε depends on λ], derived "from the second part of Nachbar's (2005) Theorem 1".
- Conclusion: "The case that remains problematic is Bayesian learning of fully mixed equilibria". — [Norman WP PDF](https://users.ox.ac.uk/~sjoh0644/files/BayesP6.pdf); [GEB article page](https://www.sciencedirect.com/science/article/pii/S0899825622001294)

**Kang, "Reasonably reasoning AI agents can avoid game-theoretic failures in zero-shot, provably", arXiv:2603.18563 (2026)** [from abstract + grep]
- Agents are posterior samplers (PS-BR) with a "menu grain of truth". They escape Nachbar by "formally adopting the on-path relaxation and non-MM* in Norman (2022)". No computability. — [arXiv:2603.18563](https://arxiv.org/abs/2603.18563)

**Huttegger, Walsh & Zaffora Blando, "Algorithmic randomness and the weak merging of computable probability measures", arXiv:2504.00440 (2025)** [from abstract]
- Characterises Martin-Löf and Schnorr randomness through Kalai–Lehrer weak merging between *computable measures*. This is a merging tool, not a game impossibility. — [arXiv:2504.00440](https://arxiv.org/abs/2504.00440)

**Kosoy / infra-Bayesian line (Alignment Forum, non-peer-reviewed)** [from search snippets]
- "Infra-Bayesian haggling" proposes a repeated-game learning algorithm that "typically (but not always)" leads to Pareto-efficient outcomes. Infra-Bayesianism is pitched as an answer to non-realizability (a grain of truth is not needed). No computable-impossibility theorem was found. — [AF: infra-Bayesian haggling](https://www.alignmentforum.org/posts/gBgw7mbLNYv5qzDLG/infra-bayesian-haggling)
- Related computational work: arXiv:2610.08740 ("On the Computational Tractability of Robust Bandits", 2026), which cites LTF16/FTC15. It concerns bandits, not games. — [arXiv:2610.08740](https://arxiv.org/abs/2610.08740) [from abstract]

**Textbook.** Hutter, Quarel & Catt, *An Introduction to Universal Artificial Intelligence* (CRC, 2024) reportedly treats "Reflective Oracles" and "A Grain of Truth" (Problem 7.1) in one chapter. — [DeepMind publication page](https://deepmind.google/research/publications/33304/) [from secondary mirror; chapter content unverified]

### Inferences
- [inference] Every 2025–2026 Hutter-lab or Google paper that achieves a grain of truth for universal agents still relies on an oracle (RO or RUI). Every computable-agent result (BRIA, AIQI, posterior sampling) either assumes a grain of truth or weakens optimality (myopic, on-path, asymptotic). The oracle-free combination of grain of truth + uniform ε-Bayes-optimality + semimeasure prior is still neither proved nor refuted in what I found.
- [inference] MUPI's remark that computable approximations "will likely violate the grain-of-truth property" is the closest 2025–2026 statement to the project's claim. It is an informal limitation, not a theorem. It concerns grain-of-truth failure rather than a fixed ε̄ gap.

### Gaps
- I only checked the MUPI 202-page text for grain-of-truth, oracle, computability and limitation passages. Its appendices (C, G) may contain impossibility lemmas for decoupled computable agents that I did not read.
- Catt et al. 2023, "Self-Predictive Universal AI" (NeurIPS 2023): not read. The MUPI authors say the domination question for Self-AIXI was left open there.
- Logical Induction (Garrabrant et al. 2016, arXiv:1609.03543): I found no game-theoretic grain-of-truth section in searches. I did not re-read the paper to confirm absence.
- MIRI/AF posts 2023–2026 that formalise grain of truth: the only direct hit was the 2025 Wyeth linkpost. AF search is weak, so absence is not established.

---

## Q4. Does any 2023–2026 result establish or refute a δ-independent ε̄ impossibility for computable agents with semimeasure priors?

### Takeaway
No 2023–2026 result does, in any of the sources searched. The closest prior results are older, and none matches the target exactly:

1. **Leike thesis 2016, Thm 6.17 / LH15 UAI Thm 17–18.** Single agent, general environments. For a *specific* universal semimeasure mixture ξ′ there is a fixed ε = 1/9 such that every ε-optimal policy is Σ⁰₁-hard, hence not computable. The gap comes from normalised values (1/2 vs 1 vs 0 via semimeasure "death") and looks independent of the discount [inference]. It is not a game, it is not "for every prior", and it uses off-path histories.
2. **LH15 Thm 14 / thesis Thm 6.15 ("No AIXI is computable").** Holds for *every* UTM, but only for exact optimality. Adapted to ε-optimality, the gap is w(μ_π), which depends on the policy π, so it gives no uniform ε̄.
3. **Leike thesis Thm 5.13 (LH15b Thm 11).** Computable policies are dense in Legg–Hutter value. For a semimeasure ξ, any ε > 0 and any summable discount there is a computable policy that is ε-optimal *ex ante at the empty history*. So any impossibility must be uniform or subjective over histories, not ex ante.
4. **Nachbar 2005 MM part, as Norman 2022 reads it.** ε is chosen *after* λ (δ): "For any λ1, λ2 ∈ [0,1) there is an ε > 0". So the economics impossibility does not directly give a δ-independent ε̄ either [secondary].

### Cited findings
- **Leike thesis Theorem 6.17** (Some ε-optimal AIXI are Σ⁰₁-hard): "There is a universal Turing machine U′ and an ε > 0 such that any ε-optimal policy for AIXI is Σ⁰₁-hard."
  - Construction: ν copies ξ until o_{1:n} = 1^{n−1}0. Then α gives "rewards 1/2 forever", and β gives "rewards 1 forever if n ∈ A, otherwise the environment ν ends". The mixture is ξ′ := ½ν + ⅛ξ, and "|V*_ξ′(hβ) − V*_ξ′(hα)| > 1/9. Hence we pick ε := 1/9".
  - Leike's remark: "the former [Thm 6.15] talks about optimal policies and shows that they are not computable, but is agnostic towards the underlying universal Turing machine. The latter talks about ε-optimal policies and gives a stronger hardness result, at the cost of depending on one particular universal Turing machine."
  - Table 6.2: AIXI ε-optimal "Δ⁰₂, Σ⁰₁-hard"; AIMU (computable measure) ε-optimal Δ⁰₁.
  
  — [Leike 2016 thesis, arXiv:1611.08944, §6.3](https://arxiv.org/abs/1611.08944) [verified from full text]
- **Theorem 6.15 proof** (No AIXI is computable): adversarial μ gives reward 0 while the agent follows π*_ξ and 1 after it deviates. On-policy convergence gives V*_ξ → 0. Linearity gives V^π_ξ(æ<t) ≥ w(μ)·μ(e_{1:t}‖a_{1:t})/ξ(e_{1:t}‖a_{1:t})·V^π_μ ≥ w(μ), "since ... ξ(e1:t‖a1:t) ≤ 1". So the proof works for semimeasure ξ. — [Leike 2016 thesis §6.3](https://arxiv.org/abs/1611.08944) [verified]
- **Theorem 5.13** (Computable Policies are Dense): "{Υ_ξ(π) | π is a computable policy} is dense in [Υ̲_ξ, Ῡ_ξ]". The proof picks m with Γ_m/Γ_1 < ε/3 and memorises rational approximations of π for the first m steps. — [Leike 2016 thesis §5.3](https://arxiv.org/abs/1611.08944) [verified]
- **Theorem 6.11 / Cor 6.12.** If V*_ν is Δ⁰_n, there is an ε-optimal policy that is Δ⁰_n. For ν ∈ M^CCS_LSC (semimeasures), ε-optimal AINU is Δ⁰₂. The ε/2 grid plus a fixed tie order avoids equality tests. — [Leike 2016 thesis §6.3](https://arxiv.org/abs/1611.08944) [verified]
- **Norman 2022, Lemma 2.** Passing from a behaviour strategy to a pure strategy g1 whose actions have probability > ι under f1 turns an ε-best response into an "ε/(1 − λ1)ι-best response". This is the mechanism by which Purity-based arguments pick up a 1/(1−δ) factor. — [Norman WP](https://users.ox.ac.uk/~sjoh0644/files/BayesP6.pdf) [verified]
- **Norman 2022, Prop 1 and Prop 3.** Fixed ε′ but only for λ < λ̄ (impatient players). Corollary 1 (MM, all λ): ε depends on λ. — [Norman WP](https://users.ox.ac.uk/~sjoh0644/files/BayesP6.pdf) [verified]
- **Wyeth 2025 §8 and LTF16.** The only discussion of why impossibility is avoided is Purity violation and exact ties. Neither paper states a quantitative ε–δ relationship. — [arXiv:2508.16245](https://arxiv.org/abs/2508.16245) [verified]

### Inferences
- [inference] **Status of the project's "gap" claim:** supported, with caveats.
  - Searches found no 2023–2026 paper proving or refuting "∃ε̄ > 0 independent of δ such that no computable policy is uniformly/subjectively ε̄-Bayes-optimal under a fixed l.s.c. semimeasure prior over computable opponents in antagonistic 2x2 repeated games".
  - The project should still cite the following as the closest prior results:
    - Leike thesis Thm 6.17 (fixed ε = 1/9, semimeasure prior, single agent, specific UTM);
    - LH15 Thm 14 / thesis Thm 6.15 (every prior, exact optimality);
    - Nachbar 1997/2005 (measure beliefs; ε̄ for small δ, or ε depending on δ).
  - Without these, a novelty claim is vulnerable.
- [inference] **Quantifier warning.** Under dogmatic priors (LH15b Thm 7, used in LTF16 Ex 27), a computable π can be the *unique* ξ′-optimal action wherever V^π_ξ′(h) > ε. A "for every fixed prior" version of the target therefore needs the game structure (antagonistic payoffs, opponents only) and a nondegeneracy assumption on w to exclude this. Otherwise the statement should be "there exists a prior" or "for a natural class of priors", which is closer to Thm 6.17.
- [inference] **Uniform/subjective vs ex ante is essential.** Thm 5.13 makes an ex ante (root-only) impossibility false for every ε > 0 and every summable discount. Nachbar 1997 §3.4.1 makes the same point (project notes 03 §2).
- [inference] **Mechanism for δ-independence.** Thm 6.17 and Thm 6.15 get gaps that do not depend on the discount because values are normalised by Γ_t and the adversarial branch gives constant per-step rewards (1/2, 1, or death = 0). In a 2x2 antagonistic game, an opponent can similarly switch to a constant exploit or punish profile after a "test" history. A per-step payoff gap then turns into a normalised-value gap that does not depend on δ. Purity-style reductions (Norman Lemma 2) instead lose a factor 1/(1−δ), which is why Nachbar/Norman-type ε shrinks with patience. This suggests the δ-independent route should follow the LH15 adversarial-diagonalisation template, not the Nachbar Purity template.

### Gaps
- I could not confirm the exact text of Nachbar 2005 Thm 1 (MM part), i.e. whether ε is chosen after δ. This rests on Norman's paraphrase (Corollary 1) and the project's 2003 WP reading. The published Econometrica text is still not obtained (Wiley access).
- I did not verify whether Leike thesis Thm 6.17 assumes a particular discount. From the construction (normalised values; rewards 1/2, 1, 0) δ-independence looks immediate, but this is [inference].
- I did not check LH15 UAI Thm 17 (finite-lifetime version) against thesis Thm 6.17 (recursive value).
- **Search log (queries tried, 2026-12-03):**
  - arXiv API (submittedDate desc): all:"grain of truth"; all:"reflective oracle(s)"; au:Wyeth; au:Wyeth_C (no hits); au:Hutter_M (name collisions); all:computable AND "repeated game"; "embedded agency"/"embedded agents"; AIXI AND multi-agent; "logical induction"; AIXI; semimeasure/semicomputable; Solomonoff AND game/agents/equilibrium; computable AND "best response"; "universal prior" AND game; "mutual prediction"/"self-prediction"; abs:Kalai AND Lehrer; abs:"rational learning"; Bayesian AND "repeated game" AND Nash AND learning; Self-AIXI/self-predictive; "computable strategies".
  - Semantic Scholar citations of LTF16 (20 citers; 2022+: Kusum 2026, robust bandits 2026, AIQI 2026, Wyeth 2025 ×2, Catt 2023, Cohen 2022), of 2508.16245 (1: AIQI) and of FTC15 (7). S2 missed MUPI, so the citation graph is incomplete.
  - WebSearch: "grain of truth" computable agents impossibility semimeasure; alignmentforum grain of truth 2024/2025 reflective oracle; Oesterheld bounded inductive rationality; Kosoy infra-Bayesian grain of truth; computable Bayesian agents repeated games impossibility 2024 2025; logical induction game theory grain of truth; Hutter–Quarel–Catt book chapter.
  - Fetched: colewyeth.com (home, publications, GOT_paper.pdf), uaiasi.com (no content extracted), LessWrong linkpost.
  - Not tried: OpenAlex citations; Google Scholar (bot-blocked); the dblp author page for Wyeth.
