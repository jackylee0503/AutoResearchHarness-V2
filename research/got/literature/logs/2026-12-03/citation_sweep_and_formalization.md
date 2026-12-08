# Citation-graph sweep and formalization landscape — Computable Grain of Truth (branch A)

Target claim (for reference): for every antagonistic 2x2 repeated game and a FIXED computable / lower-semicomputable (l.s.c.) semimeasure mixture prior over computable opponent programs, there is ε̄>0 INDEPENDENT of the discount δ such that no computable policy is (uniformly / subjectively) ε̄-Bayes-optimal — without reflective oracles.

Evidence tags: **[verified from full text]**, **[from abstract]**, **[unverified]** (title, metadata, or search snippet only).
Sweep date: 2026-12-03. Generic User-Agent `research-script/1.0`; no personal data sent.

## Q1. Which existing papers overlap with the target (forward/backward citation traversal, 2019–2026 emphasis)?

### Takeaway
No paper found proves the target, i.e. a discount-independent ε̄ impossibility of computable uniform ε-Bayes-optimality against a fixed l.s.c. semimeasure mixture in a 2x2 zero-sum repeated game. Three bodies of work come close, each from a different side:

1. **Leike & Hutter (UAI 2015 / TCS 2018), Theorems 23 and 25.** This is the single-agent general-RL precedent. No exactly-optimal AIXI is computable (any universal Turing machine). For one specially constructed universal machine U′, every policy that is ε-optimal at all histories, with ε=1/9, is Σ⁰₁-hard.
2. **Nachbar 1997/2005 and Foster–Young 2001.** These are the game-theoretic impossibility results, which hinge on learnability versus consistency, or on payoff perturbation.
3. **Leike–Taylor–Fallenstein 2016 / Wyeth–Hutter–Leike–Taylor 2025.** This is the positive grain-of-truth solution, which needs reflective oracles. Its §8 says outright that the Foster–Young obstruction is avoided only because the oracle can make the two matching-pennies action values exactly equal. That is precisely the lever the target says is unavailable without oracles.

### Cited Findings

**Seed resolution (OpenAlex IDs / arXiv):**
- Nachbar 1997, *Econometrica* 65(2) — W2132260710 (131 citing works in OpenAlex) — [OpenAlex](https://api.openalex.org/works/W2132260710)
- Nachbar 2005, *Econometrica* 73(2) — W3123136839 (64 citing) — [OpenAlex](https://api.openalex.org/works/W3123136839)
- Kalai & Lehrer 1993, *Econometrica* — W2097540415 (756 citing retrieved out of 804 reported) — [OpenAlex](https://api.openalex.org/works/W2097540415)
- Foster & Young 2001, *PNAS* — W2030129051 (94 citing) — [OpenAlex](https://api.openalex.org/works/W2030129051)
- Leike, Taylor, Fallenstein 2016, UAI — W2523568623 (16 citing); arXiv 1609.05058 (S2: 20 citing) — [arXiv](https://arxiv.org/abs/1609.05058)
- Leike & Hutter "On the computability of AIXI" (UAI 2015), resolved via its journal version "On the computability of Solomonoff induction and AIXI", *TCS* 2018 — W2772878991 (22 citing); arXiv 1510.05572 — [arXiv](https://arxiv.org/abs/1510.05572)
- Nachbar & Zame 1996, *Economic Theory* — W1995892667 (53 citing) — [OpenAlex](https://api.openalex.org/works/W1995892667)
- Wyeth, Hutter, Leike, Taylor 2025, "Limit-Computable Grains of Truth for Arbitrary Computable Extensive-Form (Un)Known Games", arXiv 2508.16245 (cs.GT, 22 Aug 2025). Not indexed by OpenAlex title search; S2 shows 1 citing paper — [arXiv](https://arxiv.org/abs/2508.16245)
- Extra seeds added during the traversal: Norman 2022 GEB "The possibility of Bayesian learning in repeated games" (W4296545239, 8 citing); "Limits to rational learning" JET 2015 (W1575024552, 1 citing); Fallenstein–Taylor–Christiano "Reflective Oracles" (LNCS W2184228419, 19 citing; arXiv W1858408222, 6 citing); EUPI 2025 (S2: 11 citing); Dargaj–Simonsen arXiv 2005.13921 (S2: 2 citing).

**Key full-text facts:**
- Leike & Hutter TCS 2018, Definition 19: "A policy π is ε-optimal in environment ν iff V*_ν(h) − V^π_ν(h) < ε for all histories h". This is a *uniform* (every-history) notion, the same as the target's "uniformly ε-Bayes-optimal" — [verified from full text] [arXiv 1510.05572](https://arxiv.org/abs/1510.05572)
- Leike & Hutter TCS 2018, Theorem 25: "There is a universal Turing machine U′ and an ε>0 such that any ε-optimal policy for AIXI is Σ⁰₁-hard." The proof builds ξ′ := ½ν + ⅛ξ and shows |V*_ξ′(hβ) − V*_ξ′(hα)| > 1/9, so ε := 1/9. The margin uses normalized values: rewards ½ forever versus 1 forever versus a terminating semimeasure. The authors note it holds only "at the cost of depending on one particular universal Turing machine", and list extending the lower bounds to all UTMs as an open question (§8.2) — [verified from full text] [arXiv 1510.05572](https://arxiv.org/abs/1510.05572)
- Leike & Hutter TCS 2018, Theorem 23: "No AIXI is computable … for any universal Turing machine U". The proof uses an adversarial environment that gives reward 0 while the agent follows π*_ξ and reward 1 once it deviates. This is the ε=0 analogue of the target — [verified from full text] [arXiv 1510.05572](https://arxiv.org/abs/1510.05572)
- Leike PhD thesis 2016, Theorem 5.13 ("Computable Policies are Dense"): {Υ_ξ(π) : π computable} is dense in [Υ_ξ_min, Υ_ξ_max]. The proof memorizes the optimal policy for the first m steps, where Γ_m/Γ_1 < ε/3. So **root-value** ε-optimality IS computably achievable for any fixed discount. The target therefore must use a uniform (all-history) or subjective on-path notion, and the m needed depends on the discount — [verified from full text] [arXiv 1611.08944](https://arxiv.org/abs/1611.08944)
- Wyeth et al. 2025 §8 (near-verbatim copy of Leike thesis §7.6): states Nachbar's four conditions (Learnability, Caution & Symmetry, Purity, Consistency) and says the reflective class P^O_refl escapes Nachbar by violating *Purity*. On Foster–Young: "the oracle has enough influence on the exact values in the Bayesian mixture that the values of two actions in matching pennies can be made exactly equal." This is direct evidence that the oracle-completion step is what defeats the FY01-style obstruction — [verified from full text] [arXiv 2508.16245](https://arxiv.org/abs/2508.16245); [arXiv 1611.08944](https://arxiv.org/abs/1611.08944)
- Wyeth et al. 2025, abstract: the solution "can naturally be computationally approximated arbitrarily closely", i.e. limit-computable, not computable. Theorem 6 says a semimeasure has l.s.c. conditionals iff it equals λ_T for some probabilistic TM T — [verified from full text] [arXiv 2508.16245](https://arxiv.org/abs/2508.16245)
- EUPI (Meulemans et al. 2025, arXiv 2511.22226) introduces a second oracle type, the "Reflective Universal Inductor" (RUI). Unlike reflective oracles, it "excludes non-halting probability mass". Its cost is that agents get only a bounded number of oracle calls per action, which "makes optimal infinite-horizon planning impossible", so only k-step optimal planning is formalized. It is still an oracle model, not computable — [verified from full text] [arXiv 2511.22226](https://arxiv.org/abs/2511.22226)

**Deduplicated candidate table**

Overlap verdicts: direct = proves essentially the target; partial = shares a key ingredient (setting, notion, or technique) but differs materially; none = topically adjacent only.

| # | Paper | Year | Venue | One-line relevance | Verdict | Evidence |
|---|---|---|---|---|---|---|
| 1 | Leike & Hutter, "On the Computability of AIXI" / "…Solomonoff induction and AIXI" | 2015 / 2018 | UAI 2015 / TCS | Thm 23: no computable optimal AIXI (any UTM). Thm 25: ∃U′, ε=1/9 such that every uniformly ε-optimal policy is Σ⁰₁-hard. Single-agent, general environments, one bad UTM. | **partial (closest single-agent precedent)** | [verified from full text] [arXiv](https://arxiv.org/abs/1510.05572) |
| 2 | Leike, "Nonparametric General Reinforcement Learning" (PhD thesis) | 2016 | ANU / arXiv 1611.08944 | Thm 5.13: computable policies are dense in root value, so root ε-optimality is computable. §7.6 grain-of-truth vs Nachbar/FY01. | **partial (sets the boundary: the target must be uniform/subjective)** | [verified from full text] [arXiv](https://arxiv.org/abs/1611.08944) |
| 3 | Nachbar, "Prediction, Optimization, and Learning in Repeated Games" | 1997 | Econometrica | Bayesian learnability + ε-consistency is impossible for "neutral" belief classes in games like matching pennies. | **partial (game-theoretic ancestor)** | [verified via the restatement in Wyeth §8]; original [unverified from full text] |
| 4 | Nachbar, "Beliefs in Repeated Games" | 2005 | Econometrica | Extends 1997 to weak learnability; conventional classes. | **partial** | [verified via the restatement in Wyeth §8]; original [unverified from full text] |
| 5 | Foster & Young, "On the impossibility of predicting the behavior of rational agents" | 2001 | PNAS | Perturbed-payoff impossibility; in matching pennies, rational agents randomize only on exact ties. | **partial (mechanism the target reuses or replaces)** | [verified via the discussion in Wyeth §8] |
| 6 | Nachbar & Zame, "Non-computable strategies and discounted repeated games" | 1996 | Economic Theory | A computable strategy with no computable best response (PD-like games). Exact best responses against one opponent, not a mixture. | **partial** | [from OpenAlex metadata] [unverified from full text] |
| 7 | Leike, Taylor, Fallenstein, "A Formal Solution to the Grain of Truth Problem" | 2016 | UAI | Positive result *with* reflective oracles. Limit-computable reflective oracle. | **partial (the oracle-based counterpart)** | [verified via the thesis §7] [arXiv](https://arxiv.org/abs/1609.05058) |
| 8 | Wyeth, Hutter, Leike, Taylor, "Limit-Computable Grains of Truth for Arbitrary Computable Extensive-Form (Un)Known Games" | 2025 | arXiv 2508.16245 (cs.GT) | Generalizes LTF16. Semimeasure ↔ pTM correspondence (Thm 6). §8 attributes escaping FY01 to the oracle equalizing values. Limit-computable approximation. | **partial (positive counterpart; the target is its oracle-free negative)** | [verified from full text] [arXiv](https://arxiv.org/abs/2508.16245) |
| 9 | Fallenstein, Taylor, Christiano, "Reflective Oracles: A Foundation for (Classical) Game Theory" | 2015 | LORI (LNCS) / arXiv 1508.04145 | Defines reflective oracles; Nash equilibria via oracles. | partial | [from abstract/metadata] |
| 10 | Fallenstein, Soares, Taylor, "Reflective Variants of Solomonoff Induction and AIXI" | 2015 | AGI (LNCS) | Reflective AIXI. | partial | [unverified] (title/metadata; cited in Wyeth refs) |
| 11 | Meulemans, Nasser, Wołczyk, Weis et al., "Embedded Universal Predictive Intelligence" | 2025 | arXiv 2511.22226 | Multi-agent self-predictive AIXI. Grain of truth via RUI oracle or reflective oracles. RUI forbids infinite-horizon optimal planning. | partial (another oracle route; no computable impossibility) | [verified from full text] [arXiv](https://arxiv.org/abs/2511.22226) |
| 12 | Norman, "The possibility of Bayesian learning in repeated games" | 2022 | Games & Econ. Behavior | Counter to Nachbar: only optimal play needs to be learnable; positive results in coordination games. Not about computability. | partial (scope: counters Nachbar in non-antagonistic games) | [from abstract] [OpenAlex](https://api.openalex.org/works/W4296545239) |
| 13 | Noguchi, "Bayesian Learning, Smooth Approximate Optimal Behavior, and Convergence to ε-Nash Equilibrium" | 2015 | Econometrica | A single prior gives ε-Nash convergence "uniformly … for any discount factor less than 1" in slightly perturbed games via *smooth* approximate optimality. Relevant to the δ-uniform aspect; priors are not semimeasures, and smooth BR ≠ ε-Bayes-optimal. | partial | [from abstract] [OpenAlex](https://api.openalex.org/works/W2098467864) |
| 14 | Noguchi, "Merging with a set of probability measures: A characterization" | 2015 | Theoretical Economics | Learnable classes are those eventually generated by countable conditioning rules; applications to Nachbar's impossibility. | partial | [from abstract] [OpenAlex](https://api.openalex.org/works/W2161780037) |
| 15 | Dargaj & Simonsen, "A complete characterization of infinitely repeated two-player games having computable strategies with no computable best response under limit-of-means payoff" | 2020 / 2023 | EC'20 / JET | Necessary and sufficient conditions (involving min-max payoffs) for computable strategies with no computable best response; limit-of-means. | partial (single opponent, exact BR, not a Bayes mixture) | [from abstract] [arXiv](https://arxiv.org/abs/2005.13921) |
| 16 | Dargaj & Simonsen, "Discounted Repeated Games Having Computable Strategies with No Computable Best Response under Subgame-Perfect Equilibria" | 2022 | ACM TEAC | Same, discounted; holds "for all discount factors above some threshold" (δ-dependent). Polynomial-time decidable condition. | partial | [from abstract] [OpenAlex](https://api.openalex.org/works/W4226246080) |
| 17 | Brand & Dowe, "The IMP game: Learnability, approximability and adversarial learning beyond Σ⁰₁" | 2016 | arXiv 1602.02743 | Iterated Matching Pennies between computable learners. Σ⁰₁ learnable adversarially, Π⁰₁ not. Closest *matching-pennies × computability* precedent, but no Bayes/discount framing. | partial | [from abstract] [arXiv](https://arxiv.org/abs/1602.02743) |
| 18 | Huttegger, Walsh, Zaffora Blando, "Algorithmic randomness and the weak merging of computable probability measures" | 2025/2026 | Annals of Pure and Applied Logic (arXiv 2504.00440) | Characterizes ML and Schnorr randomness via Kalai–Lehrer weak merging. Learning side only, no optimization. | partial (prediction half) | [from abstract] [arXiv](https://arxiv.org/abs/2504.00440) |
| 19 | Zaffora Blando, "Bayesian Merging of Opinions and Algorithmic Randomness" | 2022 | BJPS | Effective Blackwell–Dubins merging. | none–partial | [unverified] (title only) |
| 20 | Leike & Hutter, "Bad Universal Priors and Notions of Optimality" | 2015 | COLT | Optimality notions depend on the choice of UTM. Relevant to "fixed mixture" quantifiers. | partial | [unverified] (cited in Wyeth refs; abstract not fetched) |
| 21 | Leike, Lattimore, Orseau, Hutter, "Thompson sampling is asymptotically optimal in general environments" | 2016 | UAI | Sampling (not Bayes-optimal) agents reach asymptotic optimality; used by Wyeth §9. | none–partial | [unverified] |
| 22 | Kim & Lee, "A Model-Free Universal AI" (AIQI) | 2026 | UAI 2026 (arXiv 2602.23242) | Asymptotic ε-optimality and asymptotic ε-Bayes-optimality under a grain-of-truth condition; single-agent. | none–partial | [from abstract] [arXiv](https://arxiv.org/abs/2602.23242) |
| 23 | "Reasonably reasoning AI agents can avoid game-theoretic failures in zero-shot, provably" | 2026 | arXiv | Posterior-sampling (not expected-utility-maximizing) agents converge weakly to Nash in repeated games. Escapes Nachbar by dropping Bayes-optimality. | partial (consistent with the target: sampling is fine, Bayes-optimality is not) | [from abstract] [OpenAlex](https://api.openalex.org/works/W7139927571) |
| 24 | Kusum, "Solomonoff Induction with Reflective Oracles" (mentors Wyeth, Ebtekar) | 2026 | arXiv 2611.14454 | Prediction-only reflective Solomonoff; learns incomplete models. | none–partial | [from abstract] |
| 25 | Wyeth & Hutter, "Value Under Ignorance in Universal Artificial Intelligence" | 2025 | AGI 2025 (LNCS) / arXiv 2512.17086 | Semimeasure loss as ignorance; Choquet-integral values and their computability levels. Relevant to defining value under a *semimeasure* prior. | partial (definitional) | [from abstract] [arXiv](https://arxiv.org/abs/2512.17086) |
| 26 | Wyeth & Hutter, "Formalizing Embeddedness Failures in Universal AI" | 2025 | arXiv 2505.17882 | Formal AIXI failure modes for joint action/percept universal distribution. | none–partial | [from abstract] |
| 27 | Suwandi, "Approximate Universal Prediction under Interaction" | 2026 | arXiv 2610.33842 | Within one fixed universal mixture, computable predictors incur a sharp 2^{K(μ)} penalty; "computability alone does not remove the penalty". | none–partial | [from abstract] |
| 28 | Alexander, "Computable Variants of AIXI which are More Powerful than AIXItl" | 2019 | J. AGI | Computable AIXI variants. | none | [unverified] |
| 29 | Martin, Everitt, Hutter, "Death and Suicide in Universal AI" | 2016 | AGI | Semimeasure loss = death; value with semimeasures. | none–partial | [from arXiv search listing] |
| 30 | Catt, Grau-Moya, Hutter et al., "Self-Predictive Universal AI" | 2023 | NeurIPS | Self-AIXI. | none | [unverified] |
| 31 | Hutter, Quarel, Catt, *An Introduction to Universal Artificial Intelligence* | 2024 | CRC (book) | Textbook; cites Nachbar, FY01, KL93, LTF16. | none (background) | [from OpenAlex citation links] |
| 32 | Loftin & Oliehoek, "On the Impossibility of Learning to Cooperate with Adaptive Partner Strategies in Repeated Games" | 2022 | ICML | Impossibility of learning against adaptive partners; not computability-based. | none–partial | [from abstract] |
| 33 | "Can a Turing Player Identify Itself" | 2006 | Economics Bulletin | Functional equivalence of TMs undecidable. | none | [from abstract] |
| 34 | "Bounded Rationality of Restricted Turing Machines" | 2015/2017 | AAMAS / AAAI | Resource-bounded best responses in repeated games. | none | [from abstract] |
| 35 | (author not checked) "Rules vs. Discretion Under Computability Constraints" | 2017 | Rev. Behavioral Econ. | Computability-constrained monetary-policy game; "no rational procedure ensures convergence of expectations". | none | [from abstract] |
| 36 | "A Constructive Proof that Learning in Repeated Games Leads to Nash Equilibria" | 2009 | B.E. J. Theor. Econ. | Constructive version of KL93 under grain of truth. | none–partial | [from abstract] |
| 37 | "Almost-Rational Learning of Nash Equilibrium without Absolute Continuity" | 2012 | Oxford ORA | Drops the grain-of-truth assumption via belief revision. | none–partial | [from abstract] |
| 38 | Ng, Yang-Zhao, Cadogan-Cowper, "The Problem of Social Cost in Multi-Agent General RL" | 2024 | arXiv 2412.02091 | Multi-agent history-based GRL survey. | none | [from abstract] |
| 39 | Weihrauch degree of Nash / "Computable Analysis and Game Theory" (Swansea thesis) | 2021 / 2024 | arXiv / thesis | Non-computability of Nash equilibria for real payoffs. | none | [from abstract] |
| 40 | Halpern, Pass, Seeman, "The Truth Behind the Myth of the Folk Theorem" | 2013 | arXiv 1312.1017 / ITCS | Computational (poly-time) equilibria in repeated games. | none | [from arXiv listing] |

### Inferences
- **Novelty gap (inference).** The target sits at the intersection that none of these covers. LH18 Thm 25 has the uniform-ε and computability ingredients but is (a) single-agent with arbitrary environments, including "heaven"-style and terminating ones, and (b) only for one constructed UTM U′. Nachbar and FY01 have the game ingredient but no computability-of-the-prior formulation. Wyeth 2025 has the semimeasure ↔ pTM machinery but proves the opposite with oracles. Restricting the environment class to computable opponents in a 2x2 zero-sum game removes the "heaven environment" freedom LH18 used, so the margin must come from the game payoffs instead. This is a substantive difference, not a corollary.
- **Discount-independence.** In LH18 Thm 25 the 1/9 margin comes from normalized values of constructed environments and the displayed bounds do not reference γ. That suggests a δ-independent ε is achievable in principle. However, Leike's Thm 5.13 shows the *root*-value version fails for every fixed discount, because computable policies can memorize the first m(ε,γ) steps. Any δ-independent ε̄ claim must be for the uniform, all-history (or subjective on-path) notion. The paper should state this distinction explicitly and cite Thm 5.13 as why the root notion is excluded.
- **Single-opponent computability results don't transfer.** In matching pennies, against a single deterministic computable opponent a computable best response exists trivially (simulate and counter). So Nachbar–Zame and Dargaj–Simonsen-type results, which concern PD-like games and min-max gaps, do not directly cover zero-sum 2x2. The hardness in the target must come from the mixture prior: Bayes-optimality forces exact tie-breaking (FY01 logic), or posterior values encode a halting-type question (LH18 logic). Wyeth §8 confirms the tie-equalization is exactly what the oracle supplies.
- **Positioning sentence for the paper.** The target can be presented as "the oracle-free converse of Wyeth et al. 2025 §8 / Leike 2016 §7.6": without the oracle's completion freedom, the FY01/Nachbar obstruction re-emerges with a δ-uniform margin.
- **Prior-dependence caveat.** "Bad Universal Priors" (LH15 COLT) and LH18 §8.2 show that results can depend on the UTM. A claim "for every fixed l.s.c. semimeasure mixture" is strictly stronger than LH18 Thm 25's "there exists U′". This is a point of novelty, but also a risk to check: for some mixtures, might a computable uniformly-ε policy exist in the 2x2 game?

### Gaps
- Nachbar 1997/2005 and Nachbar–Zame 1996 full texts were not read. Their exact quantifiers (whether ε depends on δ; whether Nachbar 2005 explicitly treats computable belief classes) are taken only from Wyeth §8's restatement. Verify before claiming novelty on "δ-independence".
- Of the KL1993 citations, only 756 of the 804 OpenAlex reports were retrieved, because pages beyond 5 were not requested and cursor paging returned HTTP 401. The roughly 48 unscreened are mostly older econ papers; low risk.
- Semantic Scholar keyword search was rate-limited (HTTP 429) and returned no results. S2 was used only for citation lists of 5 seeds. Google Scholar was not used.
- The LH18 Thm 25 proof was read only as a sketch. Whether its 1/9 margin is fully discount-independent for all summable γ (including terminating-semimeasure branches) was not checked line by line.
- The abstract of the 2026 "Reasonably reasoning AI agents…" paper names no authors in OpenAlex output; they were not checked.
- No ResearchGate, SSRN, or working-paper sweep (e.g., Nachbar's later "Learning in games" survey chapters) was done beyond what OpenAlex indexed.

## Q2. What formalizations exist (Lean/Coq/Isabelle/HOL4) of game-theoretic learning, Solomonoff induction, AIXI, Kolmogorov complexity, and computability of equilibria?

### Takeaway
There is no formalization of AIXI, the grain of truth, Bayesian learning in repeated games, or Kalai–Lehrer / Nachbar-type results in any proof assistant found. The strongest reusable base is a large, active Lean 4 + Mathlib library: AlexeyMilovanov/kolmogorov-complexity-lean, about 1,811 .lean files, created 2026-02-22, updated 2026-11-29. It already contains l.s.c. continuous semimeasures, a maximal (universal) semimeasure, conditional universal semimeasures, and Solomonoff's convergence theorem, but no agents, policies, or actions. Mathlib supplies computability (Partrec codes, halting, RE), Ionescu-Tulcea trajectory measures, and Sion/saddle-point minimax.

### Cited Findings
**Lean 4**
- AlexeyMilovanov/kolmogorov-complexity-lean (Lean 4, Mathlib-based). The README states it formalizes "essentially the whole" Shen–Uspensky–Vereshchagin book (plain, prefix, and monotone complexity, a priori probability, ML randomness) plus "Solomonoff induction, Solomonoff prediction of selected bits". Files include `AlgorithmicProbability/Semimeasure.lean`, `UniversalSemimeasure.lean`, `ConditionalUniversalSemimeasure.lean`, `MonotoneComplexity/TreeSemimeasure.lean` (defines `IsLowerSemicomputableContinuousSemimeasure`), `MonotoneComplexity/MaximalSemimeasure.lean` ("Existence of a maximal lower semicomputable continuous semimeasure"), `MonotoneComplexity/SemimeasureRealization.lean` ("Every lower semicomputable continuous semimeasure comes from a probabilistic generator", which matches Wyeth's Thm 6 direction), and `Solomonoff/Main.lean` (theorems `solomonoff_tsum_predictionError_le_complexity`, `solomonoff_ae_tendsto`; uses the *unnormalized* predictor M(b|x)=M(xb)/M(x) over binary Cantor space). No file names mention policy, agent, AIXI, or reward — [verified from repo tree/README] [GitHub](https://github.com/AlexeyMilovanov/kolmogorov-complexity-lean); announced on Lean Zulip in Feb 2026 — [Zulip archive](https://leanprover-community.github.io/archive/stream/113488-general/topic/Foundations.20of.20Kolmogorov.20complexity.html)
- cameronfreer/algorithmic-randomness (Lean 4 + Mathlib, created 2026-07-30, 69 .lean files): ML ⇒ computably random ⇒ Schnorr ⇒ Kurtz; effective objects represented by program codes with Primrec approximations — [verified from README] [GitHub](https://github.com/cameronfreer/algorithmic-randomness)
- Mathlib: `Mathlib/Computability/{PartrecCode,Halting,RE,Reduce}.lean` (Nat.Partrec.Code, ComputablePred); `Mathlib/Probability/Kernel/IonescuTulcea/{Traj,PartialTraj}.lean` (infinite-horizon process measures); `Mathlib/Topology/Sion.lean` and `Mathlib/Order/SaddlePoint.lean` (minimax); `Mathlib/Probability/Decision/Risk/*` (decision-theoretic risk). A code search found no Kolmogorov complexity in Mathlib itself — [verified via gh code search] [mathlib4](https://github.com/leanprover-community/mathlib4)
- Arthur742Ramos/minimax-theorem-lean (2026; finite zero-sum von Neumann minimax, 6 files) and Arthur742Ramos/nash-equilibrium-lean (2026; finite strategic-form games, potential games, mixed NE existence, 13 files) — [verified from README] [GitHub](https://github.com/Arthur742Ramos/minimax-theorem-lean), [GitHub](https://github.com/Arthur742Ramos/nash-equilibrium-lean)
- comavius/game-theory-lean (2026, 7 files, no README) — [verified from repo metadata] [GitHub](https://github.com/comavius/game-theory-lean)
- google-deepmind/formal-conjectures: code search returned 0 hits for "Solomonoff", "Kolmogorov", and "repeated game". "Nash equilibrium" hit only `FormalConjectures/Arxiv/2610.08796/BayesianSecurityGames.lean`. "computable" hit generic files (`FormalConjecturesForMathlib/Computability/Complexity.lean` etc.). There is no related open problem — [verified via gh code search] [GitHub](https://github.com/google-deepmind/formal-conjectures)

**HOL4**
- Catt & Norrish, "On the formalisation of Kolmogorov complexity", CPP 2021: in HOL4 they define K, prove the Kraft inequality, invariance, and uncomputability of K; the code is in HOL4's `computability/kolmogorov` directory. Catt's 2022 ANU thesis (supervisors Hutter, Veness) says "A natural next step … is to mechanise Solomonoff Induction, and then AIXI and the UAI theory", i.e. not done — [verified from full text of the thesis] [ANU repository](https://openresearch-repository.anu.edu.au/bitstreams/54b45151-594d-4507-8428-0e91671652a3/download); [CPP paper listing](https://ouci.dntb.gov.ua/works/4YO8OPa9)

**Coq/Rocq**
- CharlesCNorton/solomonoff-verified (Rocq, 2026): a single `Solomonoff.v` of 1,215 bytes, i.e. a stub — [verified from repo] [GitHub](https://github.com/CharlesCNorton/solomonoff-verified)
- Le Roux, Martin-Dorel, Smaus, "An Existence Theorem of Nash Equilibrium in Coq and Isabelle", GandALF 2017 (arXiv 1709.02096) — [from search snippet] [arXiv](https://arxiv.org/abs/1709.02096)
- A Coq development defining Kolmogorov complexity via a universal interpreter and proving invariance was reported by search, without an identifiable URL — [unverified]

**Isabelle**
- AFP "Games and economics" topic (23 entries), including `Nash_Equilibrium` (2026, finite games, Brouwer-based mixed NE), `GaleStewart_Games`, `Parity_Game`, `Neumann_Morgenstern_Utility`, `Alpha_Beta_Pruning`. There is no entry on repeated games, Bayesian learning, AIXI, or Kolmogorov complexity — [verified from AFP topic page] [AFP](https://www.isa-afp.org/topics/mathematics/games-and-economics/)
- Schäffeler & Abdulaziz: formally verified MDP solution methods in Isabelle/HOL, building on Hölzl's measure/probability library — [from search snippet] [AAAI](https://ojs.aaai.org/index.php/AAAI/article/view/26759/26531)

### Inferences
- **Feasibility.** Branch A can import Milovanov's semimeasure layer for the prior side. Note its objects are binary Cantor-space semimeasures; the target needs action-conditional semimeasures over interaction histories (chronological semimeasures), which would have to be built. The agent/value/policy layer must be written from scratch. Mathlib's Ionescu-Tulcea and Partrec code infrastructure are the natural substrate.
- **First-of-kind.** A Lean proof of the target would, as far as this sweep can tell, be the first formalization of any AIXI or grain-of-truth-type theorem, and the first formalized repeated-game learning impossibility.
- **Dependency risk.** Milovanov's library is external (not in Mathlib) and fast-moving; pin a commit.

### Gaps
- Lean Zulip was only searched via web search, not the Zulip API, so threads on "AIXI" or "repeated games" may be missed.
- The AFP "Computability" topic (12 entries) was not enumerated individually.
- The Coq algorithmic-game-theory library cited by the AFP Nash entry was not identified by name.
- Whether Milovanov's `Solomonoff` module handles non-binary alphabets or action conditioning was not checked; only the main file header was read.

## Q3. Search log — queries and counts screened (to justify absence claims)

### Takeaway
The OpenAlex forward-citation sweep screened 945 unique citing works across 11 seeds, with 177 keyword hits hand-reviewed. arXiv used 20 keyword queries and Semantic Scholar 5 citation lists (37 records). GitHub used about 25 repo queries and 13 code searches. No direct overlap surfaced in any channel.

### Cited Findings
- **OpenAlex** `works?filter=cites:<W>` (per_page 200, select incl. abstract_inverted_index). Citing counts: Nachbar1997 131; Nachbar2005 64; KL1993 756 (pages 1–5); FosterYoung2001 94; LTF2016 16; LeikeHutter TCS 53→22; NachbarZame1996 53; Norman2022 8; LimitsRational2015 1; RefOracle LNCS 19; RefOracle arXiv 6. Unique union = **945**. Keyword filter (regex: computab|semimeasure|solomonoff|universal prior/induction/AI|aixi|grain of truth|reflective|turing|algorithmic|kolmogorov|absolute continuity|impossib|nachbar|bayesian learning|learn…repeated|misspecif) gave **177** hits, of which 133 were from 2005 onward and were read by title, with abstracts for 25 — [OpenAlex API](https://api.openalex.org)
- **OpenAlex title searches** (12 queries) were used to resolve seeds. "Wyeth grain of truth limit computable" and the exact Wyeth title returned no match; the paper was resolved via arXiv.
- **Semantic Scholar** `/paper/search` (4 queries) failed on persistent HTTP 429. `/paper/{arXiv:2508.16245, arXiv:2511.22226, arXiv:1609.05058, arXiv:2005.13921, DOI:10.1016/j.geb.2022.09.002}/citations` returned 1 + 11 + 20 + 2 + 3 = **37** records, all screened — [S2 API](https://api.semanticscholar.org)
- **arXiv API** (totals in brackets):
  - `all:"grain of truth"` [18]: 3 relevant (1609.05058, 2508.16245, 1611.08944) plus 2602.23242.
  - `au:Wyeth` [16]
  - `abs:semimeasure AND abs:game` [0]
  - `abs:"universal prior" AND abs:game` [0]
  - `abs:computable AND abs:"repeated game"` [60; top 40 screened]
  - `abs:Nachbar` [0]
  - `abs:"reflective oracle(s)"` [7 each]
  - `abs:AIXI AND abs:multi-agent` [4]
  - `abs:Solomonoff AND abs:game` [6]
  - `abs:"Bayes-optimal" AND abs:computable` [144; top 40 screened]
  - `abs:"Kalai" AND abs:"Lehrer" AND abs:computable` [1: Wyeth 2025]
  - `abs:"absolute continuity" AND abs:"repeated games"` [0]
  - `abs:semimeasure AND abs:agent` [2]
  - `abs:"universal artificial intelligence" AND abs:"multi-agent"` [1: EUPI]
  - Several unquoted variants failed with HTTP 400 and were rerun with %22 encoding — [arXiv API](http://export.arxiv.org/api/query)
- **GitHub** `gh search repos`:
  - Zero hits: "Solomonoff induction lean", "AIXI formalization", "Kolmogorov complexity Isabelle/coq", "game theory lean4", "game theory coq/isabelle", "algorithmic information theory formal", "universal induction formal proof", "repeated games formalization", "kolmogorov complexity formal", "blackwell approachability formal", "bayesian learning lean", "lean4 reinforcement learning", "lean markov decision process".
  - Non-zero hits: "solomonoff" (12 screened: 1 formal Rocq stub), "AIXI" (12: implementations only), "Kolmogorov complexity lean" (1: Milovanov), "algorithmic randomness lean" (1), "Nash equilibrium lean" (2), "minimax theorem lean" (1), "game theory lean" (1), "formal-conjectures" (12).
- **GitHub code search**: formal-conjectures × {Solomonoff, Kolmogorov, Nash equilibrium, repeated game, computable}; mathlib4 × {ionescuTulcea, Nat.Partrec.Code, ComputablePred, minimax, "Kolmogorov complexity"}; Milovanov repo × Semimeasure.
- **Web search**: AIXI/Solomonoff formalization in Lean/Isabelle/Coq (none found); Isabelle/Coq Nash/repeated games; Lean Zulip Solomonoff/AIXI/Kolmogorov; AFP Kolmogorov/MDP.

### Inferences
- The absence claims ("no direct overlap", "no AIXI or grain-of-truth formalization") are supported across 5 independent channels. The residual risk is papers that cite none of the 11 seeds and use none of the searched keywords (e.g., pure computability-theory papers on "effective learning in games").

### Gaps
- No Google Scholar or DBLP sweep; no backward-reference traversal beyond Wyeth 2025's reference list (25 refs, all read, nothing new beyond Brand–Dowe 2016 and Alexander 2023 "Private Memory Confers No Advantage" [unverified relevance]).
- OpenAlex coverage of 2026 arXiv preprints is incomplete (Wyeth 2025 itself is missing), so very recent preprints citing Wyeth 2025 rely on S2's single result (Kim & Lee 2026).
