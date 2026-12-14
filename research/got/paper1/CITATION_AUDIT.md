# Citation audit: paper1_preprint.tex

Audit date: 2026-12-14. Scope: all 17 `\bibitem`s, every pinpoint citation, and every description of prior work.
Source texts were downloaded and searched directly where possible. The sources consulted were the arXiv PDFs, the PMLR PDF, the ANU accepted manuscript of LH18, the JSTOR scan of Nachbar 1997 hosted in Levine's archive, the Nachbar working papers, Crossref records and RePEc records.

**Bottom line:**
- No reference is hallucinated, and every arXiv ID resolves to the cited title and authors.
- Every pinpoint (LH15 Thm 7; LH18 Thm 23, Thm 25, Sec 8.2; Nac97 Prop 5, Rem 7; WSH13 Def 2) exists and says roughly what the paper says.
- The serious problem is how the paper describes Nachbar. Nac97 Prop 4(2) and Nac05 already prove an impossibility in which a single ε works for every δ. Section A and fix F1 give the details.

## A. Prior-work characterization problems (most important)

| # | Location | Problem | Evidence | Suggested fix |
|---|---|---|---|---|
| A1 | l.94–96, Table 1 rows 1–2, l.610–618 | **The paper omits Nachbar 1997 Prop 4(2). That result is a δ-uniform impossibility for patient players over computable strategies.** The published text (Econometrica 65(2), p. 299) says: under NWD and Assumption M, "there is an ε̄ > 0 such that, for any rational δ ∈ [0,1), any ε ∈ [0, ε̄), and any belief σ₂¹ that gives weight to all of S₂ᵀ [Turing-implementable pure strategies], Conventional Uniform ε Optimization fails for player 1". p. 296 says Assumption M holds in Matching Pennies and Rock/Scissors/Paper. Def. 3 (p. 293) defines a uniform ε-best response as ε-optimal at every history with positive probability under (own strategy, belief). That is the same "positive-evidence reachable history" notion the paper uses. So for deterministic computable π and measure-valued beliefs, the quantifier order ∃ε ∀δ ∀π (and even ∀ belief) is already in Nac97. Table 1 lists Nac97 only as "myopic", and §7 presents δ-uniformity as the differentiator. This overclaims. The new content is (i) randomized π for all δ with a δ-uniform ε, and (ii) the semimeasure prior P_U over partial programs. | Published version: http://www.dklevine.com/archive/refs4576.pdf (JSTOR scan, pp. 297–300: Prop 1(2), Prop 4(2), Assumption M, Def 3) | See F1 below |
| A2 | l.610–612, Table 1 row 1 | Nac97 Prop 5 is called a "measure-theoretic obstruction". Prop 5 is a computability argument: the conventional set is the strategies of randomizing Turing machines (Σᵢᵀ), and the belief gives weight to all of Σ₂ᵀ. Nachbar 2005, fn. 4, says: "Proposition 5 in Nachbar (1997) showed, using a computability argument…". | refs4576.pdf p. 301–302; Nac05 WP p. 4 fn. 4 (https://www.iser.osaka-u.ac.jp/static/resources/docs/dp/2003/DP0597.pdf) | Replace "established a measure-theoretic obstruction to uniform approximate optimality for sufficiently myopic players" with `showed, by a computability argument, that when beliefs give weight to all strategies implementable by randomizing Turing machines, no such strategy is uniformly $\varepsilon$-optimal for sufficiently small discount factors` |
| A3 | l.611–614 | The paper cites [Rem. 7] as if the patient/randomized case were left open, and describes Nac05 only vaguely. Nac05 explicitly closes the case Nac97 left open ("whether an impossibility result continues to hold if players simultaneously (a) ε optimize … and (b) randomize"). Its Theorem 1(2): under MM (which holds in MP and RPS), for any δ ∈ [0,1), learnable + CS + symmetric supports ⇒ not consistent. Nac05 also says Props 4 and 5 of Nac97 "are immediate corollaries of Theorem 1". Its Lemma 3(2) gives an ε that is uniform over δ ∈ [0,1) for pure strategies. For randomized strategies, ε is fixed per δ (Def. 12 "Fix δ"). | Nac05 working paper (Sept. 2003, post-referee), pp. 4, 16–18 | See F1 below. Checked against the 2003 working paper only; the Econometrica version is paywalled, so theorem numbers there are UNVERIFIED |
| A4 | l.614–615 (and l.97–98) | Norman 2022 is said to have "characterized conditions under which Bayesian learning … remains possible". He gives no characterization. The abstract says he argues that Nash convergence needs only that *optimal* play be learnable, and that a modified learnability notion is consistent in many games covered by Nachbar's result, including coordination games, with two positive examples. | https://ideas.repec.org/a/eee/gamebe/v136y2022icp142-152.html | `while Norman~\cite{Nor22} showed that, if only optimal play (rather than all possible play) must be learnable, Bayesian learning can be consistent in an important class of games including coordination games.` Intro l.97–98: `while Norman~\cite{Nor22} identified a weakened learnability requirement under which Bayesian learning in repeated games becomes possible.` |
| A5 | l.262 | WSH13 Def. 2 defines universality by adjunction for **monotone** Turing machines, not prefix machines. The definition reads: U(I(i)p) = Tᵢ(p), where I is a self-delimiting code. The paper says "prefix machines universal by adjunction". | arXiv:1111.3854v1 p. 3 | `code-level composition property of (monotone) machines universal by adjunction (cf.~\cite[Def.~2]{WSH13}; the analogous construction for prefix machines is standard, see~\cite{LV08})` |
| A6 | l.119–120, 142, 623–624 | Minor. The 1/9 constant does not appear in the statement of LH18 Thm 25. The theorem says "There is a universal Turing machine U′ and an ε > 0 such that any ε-optimal policy for AIXI is Σ⁰₁-hard", and the proof picks ε := 1/9. The content is accurate. | LH18 AAM p. 23–24 | Optional: `\cite[Thm.~25 and its proof]{LH18}`, or "a specific universal machine" in place of "a specific universal mixture" |
| A7 | l.426 | Minor. In LH15, "hell" is an environment that gives reward 0 forever after a deviation (a measure, not a partial program). The paper says "analogous", which is acceptable. | LH15 p. 5 | Optional: `analogous to the reward-zero ``hell'' environments of~\cite{LH15}` |

The remaining characterizations check out:
- Foster–Young: PNAS abstract — rational players cannot learn to predict opponents when payoffs are uncertain.
- Noguchi: Econometrica abstract — a single prior profile with smooth approximate optimal behavior gives convergence to ε-Nash.
- LTF16 and WHLT25: positive grain-of-truth results. WHLT25 uses limit-computable reflective oracles; its §8 discusses Nachbar and FY01.
- LH15 Thm 7: dogmatic prior, conditional on V_ξ^π(h) > ε; policies are deterministic, π: (A×E)* → A.
- LH18 Thm 23: "AIXI is not computable for any universal Turing machine U".
- LH18 §8.2 "Open Questions": "this result could be strengthened if it turned out that these lower bounds hold for all universal Turing machines", referring to Thm 25.
- WH25: death vs. ignorance (Choquet) semantics for semimeasure loss.
- "cf. WHLT25" for side results: WHLT25 says normalized l.s.c. weights are estimable, that dividing by Σw "is not even l.s.c.", and has Thm 26 on the computability of Thompson sampling.

### F1. Suggested replacement text for Nachbar

Table 1, replace rows 1–2 with:
```latex
Measures, computable, pure & $\exists\varepsilon\,\forall\delta$ (under Assumption~M): no Turing-implementable pure strategy is uniformly $\varepsilon$-optimal
  & Nachbar~\cite[Prop.~4(2)]{Nac97} \\
Measures, randomized, myopic & Same for randomizing Turing machines, sufficiently small $\delta$
  & Nachbar~\cite[Prop.~5]{Nac97} \\
Measures, randomized, patient & Learnable, diverse belief supports are inconsistent for each fixed $\delta$ (under MM); different model
  & Nachbar~\cite{Nac05}; cf.\ Norman~\cite{Nor22} \\
```
Related Work, l.610–618:
```latex
Nachbar~\cite[Prop.~4]{Nac97} showed that if a player's belief gives weight to all
Turing-implementable pure strategies, no Turing-implementable pure strategy is a uniform
$\varepsilon$-best response; under his Assumption~M (satisfied by matching pennies and
rock--paper--scissors) a single $\varepsilon>0$ works for every discount factor
$\delta\in[0,1)$. For randomizing Turing machines he obtained the analogous conclusion
only for sufficiently small $\delta$~\cite[Prop.~5]{Nac97}, leaving patient players open
except in nongeneric games such as matching pennies~\cite[Rem.~7]{Nac97}.
Nachbar~\cite{Nac05} extended the impossibility to randomizing $\varepsilon$-optimizers
for every fixed $\delta$ under learnability and diversity conditions on belief supports,
while Norman~\cite{Nor22} showed that weakening learnability to optimal play restores
possibility in an important class of games. Our result differs in the belief model (a fixed
prefix-weighted semimeasure mixture over possibly partial deterministic programs) and in
obtaining a margin uniform in $\delta$ for \emph{randomized} computable policies; for
deterministic policies and measure-valued beliefs, $\delta$-uniformity is already present
in~\cite[Prop.~4(2)]{Nac97}. We do not claim a general strengthening of~\cite{Nac97,Nac05,Nor22}.
```
Also revise l.616–617 and the contribution list in l.157 so they do not suggest that δ-uniformity is new in itself.

## B. Bibliography entries

| ref | status | evidence | suggested fix |
|---|---|---|---|
| FTC15 | OK | arXiv:1508.04145 is "Reflective Oracles: A Foundation for Classical Game Theory" by Fallenstein, Taylor and Christiano (17 Aug 2015); its comments say it is an extended version of the LORI-V paper. Crossref: "Reflective Oracles: A Foundation for Game Theory in Artificial Intelligence", LNCS, pp. 411–415, 2015, DOI 10.1007/978-3-662-48561-3_34. LORI 2015 = LNCS 9394 (Springer / DBLP via search). | none |
| FY01 | OK | Crossref DOI 10.1073/pnas.211534898: PNAS 98(22), 12848–12853, 2001; Foster and Young. | none |
| Hut05 | OK (minor) | Springer: *Universal Artificial Intelligence: Sequential Decisions Based on Algorithmic Probability*, Springer Berlin Heidelberg, ©2005, Texts in Theoretical Computer Science, EATCS Series. | Optional: `\emph{Universal Artificial Intelligence: Sequential Decisions Based on Algorithmic Probability}, Springer, Berlin, 2005.` |
| KL93 | OK | RePEc: Econometrica 61(5), 1019–1045 (Sept 1993). Crossref DOI 10.2307/2951492. | none |
| Lean4 | OK | Crossref DOI 10.1007/978-3-030-79876-5_37: de Moura and Ullrich, "The Lean 4 Theorem Prover and Programming Language", LNCS, pp. 625–635, 2021 (CADE-28, LNCS 12699). | none |
| LH15 | OK | PMLR: Proceedings of the 28th Conference on Learning Theory, PMLR 40:1244–1259, 2015. | none |
| LH18 | OK | Crossref DOI 10.1016/j.tcs.2017.11.020: TCS 716 (2018) 28–49; Leike and Hutter. No arXiv version exists under this title. | none |
| LTF16 | OK | arXiv:1609.05058 is "A Formal Solution to the Grain of Truth Problem" by Leike, Taylor and Fallenstein; comments: UAI 2016. | Optional: add pages `pp.~427--436` (not verified here) |
| LV08 | OK | Springer: 3rd ed., Springer New York, ©2008, Texts in Computer Science. | none |
| Mathlib | OK | Crossref DOI 10.1145/3372885.3373824: "The lean mathematical library", The mathlib Community, CPP 2020, pp. 367–381. | none |
| Nac97 | OK | JSTOR cover page: Econometrica 65(2) (Mar. 1997), pp. 275–309. Crossref DOI 10.2307/2171894. | none |
| Nac05 | OK | Crossref DOI 10.1111/j.1468-0262.2005.00585.x: Econometrica 73(2), 459–480, 2005. | none |
| Nog15 | OK | Crossref DOI 10.3982/ecta9332: Econometrica 83(1), 353–373, 2015; Yuichi Noguchi. | none |
| Nor22 | OK | Crossref / RePEc DOI 10.1016/j.geb.2022.09.002: Thomas W. L. Norman, GEB 136 (2022) 142–152. | none |
| WSH13 | OK (minor) | arXiv:1111.3854 is "(Non-)Equivalence of Universal Priors" by Wood, Sunehag and Hutter. Crossref DOI 10.1007/978-3-642-44958-1_33: LNCS, pp. 417–425, 2013. Springer lists the volume as LNCS 7070, *Algorithmic Probability and Friends* (ed. Dowe). I could not open Springer, so the LNAI subseries label is unconfirmed. | Safer: `Lecture Notes in Comput.\ Sci.\ 7070` instead of `LNAI 7070`; optionally add `(D.~L. Dowe, ed.)` |
| WH25 | OK | arXiv:2512.17086 is "Value Under Ignorance in Universal Artificial Intelligence" by Cole Wyeth and Marcus Hutter; v1 18 Dec 2025, v2 12 Mar 2026; no venue listed. | Optional: `arXiv:2512.17086v2, 2025 (revised 2026)` |
| WHLT25 | OK | arXiv:2508.16245 is "Limit-Computable Grains of Truth for Arbitrary Computable Extensive-Form (Un)Known Games" by Wyeth, Hutter, Leike and Taylor (22 Aug 2025), 42 pp. | none |

## C. Pinpoint citations

| pinpoint | status | evidence | fix |
|---|---|---|---|
| [LH15, Thm. 7] (l.116, 141) | OK | PMLR PDF p. 5: "Theorem 7 (Dogmatic Prior) Let π be any computable policy, let ξ be any universal mixture, and let ε > 0. There is a universal mixture ξ′ such that for any history h consistent with π and V_ξ^π(h) > ε, the action π(h) is the unique ξ′-optimal action." Policies are deterministic (p. 3). | none |
| [LH18, Thm. 23] (l.621) | OK | AAM ("Preprint submitted to TCS, July 18, 2017"; ANU repository bitstream 47b4e0d0…): "Theorem 23 (No AIXI is computable). AIXI is not computable for any universal Turing machine U." | none |
| [LH18, Thm. 25] (l.119, 143, 623) | OK | Same AAM: "Theorem 25 (Some ε-optimal AIXI are Σ⁰₁-hard). There is a universal Turing machine U′ and an ε > 0 such that any ε-optimal policy for AIXI is Σ⁰₁-hard." The proof picks ε := 1/9. | Optional, see A6 |
| [LH18, Sec. 8.2] (l.121) | OK | AAM §8.2 "Open Questions": the lower bounds in Thm 25 and others were proved only for a specifically chosen UTM, and "this result could be strengthened if it turned out that these lower bounds hold for all universal Turing machines". | none |
| LH18 version caveat | — | Numbering was checked against the accepted manuscript only, because the Elsevier PDF is paywalled. The UAI 2015 version (arXiv:1510.05572) numbers the same results Thm 14 and Thm 17, so they must not be cited by those numbers. | none |
| [Nac97, Prop. 5] (l.135, 610) | OK (but see A2) | Published version p. 301: "PROPOSITION 5: Let G be a stage game in which neither player has a weakly dominant strategy. There is a δ̄ ∈ [0,1) and an ε̄ > 0 such that, for any rational δ ∈ [0, δ̄), any ε ∈ [0, ε̄), and any belief σ₂¹ that gives weight to all of Σ₂ᵀ, Conventional Uniform ε Optimization fails for player 1." | see A2 |
| [Nac97, Rem. 7] (l.611) | OK | Published version p. 302: "REMARK 7: It is not known to what degree Proposition 5 extends to players who are patient (δ is high), although it does extend for some nongeneric stage games, such as Matching Pennies." The 1996 working paper numbers this remark 9; the published numbering is the one to cite. | none |
| [WSH13, Def. 2] (l.262) | OK (wording fix) | arXiv v1 p. 3: "Definition 2 (Monotone Universal Turing Machine) … often referred to as universal by adjunction … U(I(i)p) = Tᵢ(p)". | see A5 |
| Kraft's inequality [LV08] (l.274) | OK (no pinpoint) | standard content of LV08 | none |

## D. Unverifiable items
- The Econometrica 2005 published text of Nac05 is paywalled. I checked the Sept. 2003 ISER working paper DP597 instead. The paper cites Nac05 without a pinpoint, so this matters only for A3.
- The Springer chapter page for WSH13 (the LNAI vs LNCS label) is behind a login redirect.
