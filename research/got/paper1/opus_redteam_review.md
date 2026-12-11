# Referee Report: *A Uniform Impossibility Theorem for Computable Bayesian Play under a Fixed Prefix-Compiled Universal Prior*

## Verdict: **NEEDS MAJOR REVISIONS**

The headline result is clearly scoped, and the quantifier discipline is good. The trouble is that the human-readable proof of Theorem 3.1 is not a proof. Two of the four lemmas it reduces to are not well-formed mathematical statements, and the main uniformity mechanism (a $\pi$-independent wrapper $q$) is never defined. The Lean artifact may be fully correct, but the paper does not currently let a reader check the statement-to-formalization correspondence.

---

## Critical

1. **§4, "Proof of Theorem 3.1" over-claims.** The proof environment reduces the theorem to Lemmas 4.3–4.4. None of Lemmas 4.2–4.4 has a proof, and Lemmas 4.2 and 4.4 are not checkable statements:
   - Lemma 4.2 refers to "the marker histories $h$ constructed in the proof" (undefined).
   - It says the value is "bounded below in terms of $\lambda$" (no explicit bound).
   - It uses "sustains a rewarding continuation" (undefined).
   - Lemma 4.4 has the same conclusion in both branches, so as stated it is just "Theorem 3.1 for $\delta>\mu/8$".

   **Fix (pick one):**
   - **(a) Preferred for GEB/TCS.** Add an appendix with complete proofs. It must define:
     - $K_\pi$;
     - the marker histories;
     - `finiteMarkerCut`;
     - the block schedule;
     - both comparators $\rho$;
     - every inequality chain producing the constants in (1).
   - **(b) Minimum honesty fix.**
     - Rename the subsection "Proof outline".
     - Replace `\begin{proof}[Proof of Theorem 3.1]` with: "Theorem 3.1 is established by the machine-checked proof `t3_finite_proof`; the following outline indicates its structure but is not a self-contained proof."
     - Rename Lemmas 4.2/4.4 to "Step 2/Step 4 (informal)".
     - Delete "complete, self-contained" from the final sentence.

2. **§4, definition of `finiteMarkerCut` and uniformity of $q$.** The whole $\delta$- and $\pi$-uniformity of $\varepsilon$ rests on $q$ (hence $\lambda$) being independent of $\pi$. Yet the preprocessor "truncates a history at a designated marker round", and the paper never says who designates it. If the marker depends on $\pi$ or $K_\pi$, then $q$ depends on $\pi$ and the theorem collapses.

   **Fix:** Give an explicit, $\pi$-free definition of the preprocessor, e.g. "the cut point is the last round $t$ with $t=j^2$ such that …, read off from $h$ alone". Then state as a displayed lemma that $f$ is a single computable map $\Hist\to\Hist$ fixed before $\pi$.

3. **Lemma 4.1 is misstated.** The rational threshold $\eta>0$ is quantified but never used. "Nonempty subset with strictly positive probability" is already trivially given by $\{s_\pi(h)\}$.

   **Fix:** State what $K_\pi$ actually needs, e.g. "there is a computable $(h,\eta)\mapsto S_\eta(h)$ with $\{a:\pi(h)(a)\ge\eta\}\subseteq S_\eta(h)\subseteq\{a:\pi(h)(a)>\eta/2\}$" (approximate to $\eta/4$). Add the formal declaration name.

4. **§4, the central difficulty is unexplained in branch (i).** In the "mixing detected" branch, $K_\pi$ "rewards the selected path". But posterior predictions at $h$ come from all consistent programs, and $K_\pi$ contributes only $2^{-|p_\pi|}/\Ev(h)$, which can be arbitrarily small. The outline never says why the branch-(i) gain is independent of $|p_\pi|$, yet that independence is exactly what the paper claims as novel.

   **Fix:** State the precise posterior-mass inequality used in branch (i), presumably via the wrapper.

5. **Appendix A, build-breaking Unicode.** The header claims pdfLaTeX compatibility, but `verbatim` containing `∀ ℕ ∃ ε δ π ρ →` fails under pdfLaTeX, which is arXiv's default. Under XeLaTeX with Latin Modern Mono, the glyphs silently drop ("Missing character").

   **Fix (pick one):**
   - Use `fontspec` with a mono font covering these glyphs (DejaVu Sans Mono, JuliaMono) and drop the pdfLaTeX claim; or
   - Use `listings` with `literate={∀}{{$\forall$}}1 …`; or
   - Use `newunicodechar` for pdfLaTeX.

---

## Major

1. **App. A / §5.3, statement auditability.**
   - **The `∃ kraft` quantifier.** The statement reads `∃ kraft : PrefixFreeKraft U.dom, let P := utmPrior U kraft …`. If `PrefixFreeKraft` carries data rather than being a `Prop`, the theorem effectively lets the prover choose the prior. Confirm in the text that it is a `Prop`, so that proof irrelevance makes `P` unique. Better, restate the theorem with a separate lemma `kraft_of_prefixFree U.dom`.
   - **Missing definitions.** Reproduce the definitions the statement depends on: `Policy.Computable`, `historyMass`, `utmPrior`, `evidence`, `normalizedValue`, `FinitePrefixFreeUTM`, `RewardableZeroCounterGame`. "Roughly 200 lines" should be in the appendix, not asserted.
   - **Reproducibility.** Give the repository commit hash and the Mathlib revision. Recommend an independent kernel replay (e.g. `lean4checker`).

2. **Def. 2.4 vs Lean: existential vs bundled data.** The paper defines $\GameClass$ by "there exist $c,v,\gamma$". The Lean structure bundles $(c,v,\gamma)$, so $\varepsilon$ in Lean depends on this witness data, not on $u$ alone.

   **Fix:** Define $\GameClass$ as tuples $(u,c,v,\gamma)$, or remark that the choice is immaterial because the statement is $\forall G\,\exists\varepsilon$.

3. **"Formalized" labels are unverifiable.**
   - Lemmas 4.1 and 4.3 say "formalized" with no declaration name.
   - The informal Lemmas 4.2/4.4 cannot match any formal statement, since they are not precise.

   **Fix:** Give a declaration name and the exact formal signature, in an appendix table, for each lemma, or remove the label.

4. **"Note on formalization methodology" is factually inconsistent.** It says the "sole unformalized remark" is Remark 3.4. But two other unformalized claims exist:
   - §6 item 4 ("a $4\times2$ game … defeats the present construction (paper argument)");
   - Remark 2.3's claim about WSH11 machines.

   **Fix:** Enumerate all unformalized claims and move the AI-assistance disclosure to an Acknowledgments section.

5. **Remark 3.4 and §6(4) assert results without argument.** "There exists an abstract universal machine … for which the conclusion fails" and "a $4\times 2$ game … defeats the construction" are both claimed without proof.

   **Fix:** Supply the counterexamples in an appendix, or rephrase as "we expect"/"Claim (proof omitted)". Also note that the Remark 3.4 machine is presumably non-effective; the remark says "in the present axiomatic framework", but make the reliance explicit.

6. **Remark 2.3, unproved claim about standard machines.** The claim that (ii) holds for "standard prefix machines universal by adjunction" is nontrivial in the interactive setting. You must show:
   - $\dom$ is history-independent and prefix-free;
   - $qp\in\dom$ for *all* $p\in\dom$.

   **Fix:** Prove it, or downgrade to "we expect … for suitable encodings".

7. **Prop. 3.3: (a) is vacuous and (d) needs a definition.**
   - (a): $2^{-|p|}$ is always computable, so "program weights are computable" says nothing. State the actual property, e.g. "$\dom$ is decidable and $\eval$ is partial recursive, so $P_{U_0}$ is lower semicomputable."
   - (d): Define "exactly Bellman-optimal" as $\forall h\,\forall\rho:\ \NV^{\pi^*}_\delta(h)\ge\NV^\rho_\delta(h)$, ranging over all (not only computable) $\rho$.
   - "Equivalently" after Theorem 3.1: define $\varepsilon$-Bayes-optimality as $\NV^\pi(h)\ge\sup_\rho\NV^\rho(h)-\varepsilon$ and note that the sup over computable $\rho$ equals the sup over all $\rho$.

8. **§2, edge case.** $\GameClass=\emptyset$ unless $m,n\ge2$:
   - (G1) and (G4) together force $n\ge2$;
   - (G1) and (G2) together force $m\ge2$.

   **Fix:** State this. "Fix $m,n\ge1$" makes the theorem vacuous for degenerate dimensions.

9. **Citations: characterization and pinpoints.**
   - **Norman 2022** is titled *The possibility of Bayesian learning in repeated games*. Characterizing it as analyzing "belief-class obstructions" (Intro; Table 1) appears to invert its thrust. Re-read and recharacterize. Verify the page range (I believe 142–152, not 184–206).
   - **Pinpoint numbers.** Verify all of: Nac97 Prop. 5 and Rem. 7; LH15 Thm. 7; LH18 Thms. 23 and 25 and Sec. 8.2. LH18's TCS numbering differs from the ALT/UAI conference versions.
   - **"Exact AIXI optimality is incomputable for every universal machine" [LH18, Thm. 23].** If this is accurate, then the $\varepsilon=0$, fixed-$\delta$ analogue of Prop. 3.3(d) is close to known. Say so explicitly in the novelty paragraph.

---

## Minor / Polish

1. **Eq. (1):**
   - The constant named $a$ clashes with actions $a\in[m]$ and with $a^*$; rename it (e.g. $\kappa$).
   - Note when the second term of the min binds: $\tau/(2m)<\kappa$ iff $m>512/(\mu\gamma)>512$. If it never binds for the cases of interest, say so or drop it.
2. **§2, evidence depends on the game.** $\Ev(h)$ and $\nu(h)$ depend on $u$ via $\Ind[r_t=u(a_t,b_t)]$; write $\Ev_G$, as Lean does (`G.evidence`). Also, "$P_U$ at the history-likelihood level" and $\Ev$ are the same object, so merge them.
3. **§2, Def. 2.4 commentary.**
   - (G3) is "the row player's minimax value is $\le v$"; say so.
   - (G4) forces $v+\gamma\le1$.
   - "Asymmetric $2\times2$ variants" is vague; give the family.
4. **§4 ordering.** Lemma 4.3 uses "marker history" before markers are defined (§4.2). Lemma 4.4(i): replace "to handle $m\ge3$ (treating every row outside $a^*$…)" with "every row other than $a^*$ is treated as a deviation".
5. **Lean leakage in mathematical text.** Remove from theorem headers and prose and move to Table 2:
   - `finiteMarkerCut`, `detected_mixture_loss`, `undetected_safe_value`, `PrefixFreeKraft U.dom`, `RewardableZeroCounterGame m n`;
   - the "t3_…" names in theorem titles.
6. **Undefined jargon.** "Hell twins" is not defined. Define it, and credit the "hell" construction of LH15.
7. **"Termination $=0$ convention"** (×4) → "termination-as-zero-reward convention".
8. **Abstract.**
   - Remove `Definition~\ref{def:utm}`; arXiv abstracts are plain text.
   - Trim "$\varepsilon$ depends only on $U$ and $G$, and is uniform over both $\delta$ and $\pi$". It is redundant with the preceding sentence.
9. **Intro, KL93.** KL93 assume absolute continuity, of which a grain of truth is a special case, and conclude that play eventually is $\varepsilon$-close to $\varepsilon$-Nash play. "Asymptotic convergence to Nash equilibrium" overstates this.
10. **Tone.**
    - "Our contributions are fourfold" → "We make four contributions."
    - "Notice that" → "Note that".
    - "Nachbar demonstrated … generally incompatible": state the actual hypotheses (conventional belief classes, myopia/genericity).
11. **§5 vs Table 3, novelty of computable $\rho$.**
    - Table 3 lists "computable $\rho$" as a strengthening, while §5 says this is not novel. Reconcile, e.g. "comparator restricted to computable policies (technical)".
    - In §5, write "within $\delta^N$ in normalized value".
12. **Table 3 line counts.** The ladder totals 9,922 lines versus the "≈18,000" claimed. Explain where the rest lives (Core, Semimeasure, etc.).
13. **Bibliography.**
    - **Hut05** is never cited. Cite it (AIXI, semimeasures) or remove it.
    - **WSH11:** the key says 2011 but the entry says 2013. Add the volume title (*Algorithmic Probability and Friends*) and pp. 417–425, and use a key like `WSH13`.
    - **LTF16:** add AUAI Press, pp. 427–436.
    - **FTC15:** cite the published LORI 2015 version (LNCS 9394).
    - **Kraft and prefix machines:** add Li–Vitányi.
14. **Affiliation.** "Department of Mathematics / Computer Science" is ambiguous; name the actual department.
15. **Typography.**
    - Long `\texttt` identifiers in running text cannot hyphenate: `finiteCodeUTM_prefixCompile`, `LimitComputableWeights.lean`, `utm_wrapped_marker_value_lower` (the last in a lemma head). Expect overfull boxes; check the log.
    - Fix with `\path` from `url`/`xurl`, or allow breaks at `.`/`_`.
    - The `l` column in Table 3 squeezes the `Y` column; consider `p{0.42\linewidth}`.
16. **MSC.** Consider adding 91A26 (rationality and learning in games).
17. **Remark 3.2** repeats §1.1 almost verbatim; shorten it or merge it into §1.1.