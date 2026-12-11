# Referee Report: *Where Oracles Are Needed for a Computable Grain of Truth* (Paper 2, revised)

**Verdict: NEEDS MINOR REVISIONS.** I found no mathematical error, and the proof sketch checks out up to constants. Items M1–M4 below are still mandatory: each is a gap in what the paper's text lets a reader audit.

---

## Critical

None.

---

## Major

**M1. Prop. 3.1's hypothesis is never defined.**
- "Universal by adjunction" is only gestured at ("Adapting this … yields").
- Proving fixed-prefix compilation requires the machine $T_f(p,h) := \eval(p, f(h))$ to appear in the enumeration $(T_i)$. That in turn needs $\eval$ to be jointly effective, or the enumeration to be closed under computable preprocessing.
- Open Problem 3 implies the baseline machines are *not* required to be jointly partial recursive. So the class over which adjunction is taken is ambiguous.
- Fix: state a formal Definition (enumeration, domain condition $\dom T_i = \dom$, effectivity) matching `AdjunctionUTM.lean`.

**M2. The logical order of the results is inverted, which inflates their apparent independence.**
- Thm. 4.2 applies to *every* prior with $\CoversPure_\C \wedge \SelfDom_\C$, measure or not.
- Hence the impossibility halves of Thm. 3.2 and Thm. 3.3 are immediate instances. Their real content is *existence* of such priors (non-vacuity).
- Fix: either present Thm. 4.2 first, or add a remark after Thm. 3.3 stating this explicitly.
- Thm. 3.4 (no $\SelfDom$) is the only prior-side result that is not an instance of Thm. 4.2. The thesis that DetEst is "the common sufficient mechanism behind **all** of these impossibility results" therefore overclaims. Restrict it to the $\SelfDom$ results, or explain how Thm. 3.4 fits.

**M3. There are paper-only arguments despite the "zero paper-only proofs" claim.**
- The normalization argument after Thm. 3.3 (kernels → $\sum w_i = 1$, i.e. `IsMeasurePrior`) is unformalized. Yet Table 1 and §7 use it to say H4 is "unnecessary".
- Fix (pick one):
  - formalize a corollary that yields `IsMeasurePrior`, or
  - label the argument as paper-only.
- Likewise label as informal: Remark 4.3, the Purity-selector derivation (§2.1), and the bounded-discount sketch.

**M4. The appendix is insufficient for statement auditing.** Trust in a formal theorem is only as good as its definitions. The following are not reproduced:
- `FiniteSemimeasurePrior`
- `CoversPureIn`, `SelfDomIn`, `DetEst`
- `ExactlyOptimal`, `normalizedValue`, `evidence`, `historyMass`
- `IsMeasurePrior`
- the Thm. 3.4 statement

Two consequences need explicit treatment:
- **Weights encoding.** In Lean, `Index : Type` carries no `Countable` instance. If weights are `ℝ`-valued, a non-summable `tsum` is junk `0`. Remark 4.3's countability argument then fails as stated. Show the weight type (`ℝ≥0∞`, or `ℝ` + `Summable`).
- **Quantifier order in Thm. 3.4.** Show the Lean statement for the claimed order ($\exists\varepsilon$ before $\forall P$). Thm. 3.4 is the strongest new claim and has no proof sketch at all.

---

## Minor / Polish

1. **§4.1, step (2).**
   - The displayed "contradicting" chain is true, not contradictory. Write: $\alpha(\alpha\mu-\eta-\varepsilon_0) \le \alpha S \le \eta + 2m\varepsilon_0$, impossible for $\eta,\varepsilon_0 = O(\alpha^2\mu/m)$.
   - Off-predicted opponent branches add another $\eta$: $Q(a_t) \le 2\eta + \delta V_{t+1}$. This is harmless, but state it.
2. **§4.1, step (1).** "Square-marker block replay", "wrapper dichotomy" and "$\C$-bucket approximation" are undefined. Give a one-sentence gloss each or a precise pointer into [Lee26a]. Also add 3–5 line sketches for Thms. 3.2, 3.4 and 4.1. GEB/TCS readers will not read Lean.
3. **Remark 4.3.** "Non-vacuous for countable closed classes" is false in general, since countability is necessary but not sufficient. Write "can be non-vacuous; non-vacuity for $\C_{\mathrm{comp}}, \C_X$ is witnessed by Thms. 3.2/4.1."
4. **§6.2, event-log claim.** "Deterministic event-log replay matching final states across all 7 production runs" conflicts with item 2 (a corrupted archive repaired by hand). Reconcile: which run, and does replay reproduce the *repaired* file?
5. **§6 vs Table 2, file names.** §6 names `Games/Task3A.lean` and `Games/H4MeasurePrior.lean`, and the statement `MeasurePriorExistsStatement`. None appear in Table 2. Add an import/alias chain, e.g. `OracleXImpossibility.lean` → `Task3A.lean`.
6. **Harness jargon.** Rename `task1b2_of_abstract` and `task3a_of_abstract`, or add readable aliases. Drop "gate-verified" from §4.1. Labels H4-a/b/c, H5-B1 and H5-A′ (with no B2 or A) are residues of the deleted Lemma T/R1 material: renumber or drop.
7. **Def. 2.1 numbering.** "C1, C2, C3, C5 following our relativization analysis" refers to analysis not in this paper. Renumber C1–C4 and add a footnote that unbounded minimization is unnecessary.
8. **Comparator citation and invocation.** `lake comparator --paranoid` needs a citation, a version, and the exact invocation. Disclose any sandbox override (e.g. if run under macOS `sandbox-exec` with `--inadvisably-no-sandbox`, say so) and the host platform.
9. **Mathlib pin and relative computability.**
   - "Mathlib revision v4.36.0" should be a commit hash.
   - Confirm `ComputableIn (oracleSet X)` is upstream Mathlib, not a local definition. If local, say so and reproduce it.
10. **"6,197 jobs … zero prebuilt `.olean`".** Clarify whether the Mathlib cache was used.
11. **Purity terminology.** The selector property in §2.1 is not Nachbar's Purity, which is a belief-class closure condition. Rename it (e.g. "pure-selector property") or state the relation to [WHLT25, Sec. 8] precisely.
12. **Prop. 5.2 citation.** Cite K. de Leeuw, E. F. Moore, C. E. Shannon and N. Shapiro, *Computability by probabilistic machines*, Automata Studies (1956), for the folklore. Replace "external randomized tie-breaking mechanism": a reflective oracle is a non-unique function, not a randomizer.
13. **Pinpoints to verify.**
    - [Nac97, Prop. 5; Rem. 7]
    - [Lei16, Thm. 5.13]: is the ex-ante policy computable or only limit-computable (cf. [LH18])? If the latter, "H6 essential" does not apply to computable agents.
    - [WSH13, Def. 2]
14. **"H6 essential" scope.** [Lei16] and [FY03] are different models. Soften "H6 essential" to "the literature indicates H6 cannot be dropped in related models".
15. **Unverifiable companion citation.** [Lee26a] has the same date. Add an arXiv ID or repository tag.
16. **Abstract.**
    - "Replaced by universal-by-adjunction machines" is inaccurate: Prop. 3.1 *derives* fixed-prefix compilation, so write "derived from".
    - At ~230 words the abstract is long; trim to ≤150 by cutting the axiom list (keep it in §6).
17. **Table 2 overflow.** Long `\nolinkurl` names (e.g. `PositiveSecurityMeasure.positive_security_measure_impossibility`) will break mid-identifier. Options: drop namespaces into the file column, use `\footnotesize`, or set the table in landscape.
18. **Font fallback.** Latin Modern Mono lacks `∀ ℕ ρ δ ε ¬`, so glyphs drop silently. Hard-require DejaVu Sans Mono, or use `listings`/`minted` with a Unicode-complete font and fail loudly if it is missing.
19. **Running head.** The short title will crowd amsart's uppercase header. Use "Oracles and a Computable Grain of Truth".
20. **§4.1 vs Thm 4.1 reference.** "§4.1" collides visually with Thm. 4.1. Refer to "the proof overview (Section~4.1)" explicitly.