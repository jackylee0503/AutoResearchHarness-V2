# Final pre-release red-team: `paper3_v0_2.tex` (27 pp.)

Reviewer: adversarial referee (Opus). Date: 2026-12-14.

**What I read**
- `paper3_v0_2.tex`, all 1975 lines.
- The PDF text, extracted to get the theorem numbering and to confirm the PDF matches the .tex (no `??`).
- `VerifyPaper3.lean` at d427735.
- The Lean statements of every declaration that is new or changed since V02:
  - `forced_endpoint_mono`, `equality_w_one_nonvacuity`, `oracle_conditional_nonneg`, `literal_headlines_nonneg`,
    `sampler_literal_teps`, `sampler_literal_tsamp`, `literal_bridge`, `sampler_literal`;
  - their base statements `EQ1Statement`, `EQ2Statement`, `OLCondStatement`, `TSampStatement`, `TSampEpsStatement`;
  - spot-checks of `LowerStatement` and `endpoint_rate`.
- `checks/cleanreplay_*` logs, HANDOFF.md, AUDIT4_LATE_DECLS.md, PRIOR_WORK_AUDIT{,_V02}.md, REDTEAM_OPUS_V02.md.
- arXiv abstract pages of 2508.16245, 2511.22226 and 2611.14454, to check the bibliography.

I did not compile any scratch Lean file this round. Every statement comparison below was done by reading the
declarations.

**Counts: BLOCKER 0 · MAJOR 2 · MINOR 5 · NIT 10.**
- No cited Lean declaration is misquoted in a way that changes the mathematics.
- Both MAJORs concern disclosure and artifact access, not correctness.

Theorem numbers below follow the PDF: Thm 5.2 = E1, Prop 5.6 = E2mono, Thm 6.3 = olcond, Thm 6.11 = lit,
Thm 6.15 = T.

---

## 1. Status of the V02 items

| V02 item | Status | Where (tex line) |
|---|---|---|
| MAJOR-1 title | Fixed ("KFG-Conditional Lean Formalization") | 59–62 |
| MAJOR-2 abstract (v) | Fixed. Only the exact hit without depth and the count bound at ε=0, rational 0≤δ<1 | 105–111 |
| MAJOR-3 Thm 6.15 vs `sampler_literal_teps` | Fixed. New `sampler_literal_tsamp` states the set equality; (i)/(ii) split matches Lean (see §2) | 1109–1133 |
| MAJOR-4 KFG citations | Fixed: Kak41, Fan52, Gli52, AB06 Ch. 17, plus the closed-graph ⇒ uhc sentence | 193–194, 863–866 |
| MINOR-1 δ=0 | Fixed by Lean (`*_nonneg`). The old 0<δ is mentioned only as the earlier declaration | 828–841, 977, 1001 |
| MINOR-2 E1 non-vacuity | Fixed by Lean (`equality_w_one_nonvacuity`, fair-coin ν). The counterexample sentence is correct | 669–676 |
| MINOR-3 "probability 1" | Fixed | 1171–1172 |
| MINOR-4 Cor 3.4 remark | Fixed. Conclusion, not hypotheses; the reading is tagged [P] | 448–454 |
| MINOR-5 pathSum vs path measure | Fixed ("inside the proof … not separately declared") | 322–325 |
| MINOR-6 Mathlib reuse in the replay | Fixed | 1474–1477, 1776–1780 |
| MINOR-7 §9.3 audit sentence | Fixed (AUDIT4 described) | 1573–1580 |
| MINOR-8 process jargon | Mostly fixed. The process detail moved to App. A, and the knife-edge declarations moved out of `VerifyPaper3.lean`. App. A still has internal-process wording ("targets were fixed again", "revision of the tooling"). Acceptable in an appendix | 1755–1765 |
| MINOR-9 standard references | Fixed: Kal21, Pin64, CK11, dMU21, Car19, KL94, San98, Har73, plus LH14 correctly as Lattimore–Hutter (per PRIOR_WORK_AUDIT_V02 §1.6) | bib |
| MINOR-10 contributions paragraph | **Partially fixed.** The four-item Contributions paragraph exists (149–185), but the old "Results" bullet list (202–244) duplicates it. The intro is now longer than before (NIT-9) | 149–244 |
| MINOR-11 §10.3 proof facts | **Partially fixed.** F1–F3 are stated, but the extension also needs a fourth fact that is not listed (MINOR-1 below) | 1710–1719 |
| MINOR-12 uniform strategy | Fixed, tagged [P] with a sketch. The sketch is correct (§5) | 889–895 |
| MINOR-13 prior-work audit | Fixed for a preprint (V02 audit). GT08 and Jor93 are disclosed as unread | 1350–1352, O10 |
| NIT-1 … NIT-10 | All fixed: log(k+2), "witnesses", "rooted at", output bit now i, round index now j, crossing point now θ, Thm 7.3 now J, "need not commute", Hut03/Hut05 split, Nor22 volume and pages, App. C location, k≥1, the Rem 4.7 reading, the "under the dominance hypotheses" qualifier, the evidence floor. Small leftovers are in NIT-6 | — |

---

## 2. Statements vs Lean (new or changed items)

| Paper item | Declaration | Verdict |
|---|---|---|
| Thm 5.2 E1 (659–665) | `EQ1Statement` (iii) | Match. "Reachable under π" = `0 < π.historyMass h`. "Positive ν-mass" matches. |
| E1 non-vacuity (669–673) | `equality_w_one_nonvacuity` | Match. The witness is: ∃P over `Unit`, fair ν, `uniform`, w=1, δ=½, ε=¼, with ε=(1−δ)/2 and w=1 as conjuncts. It is called degenerate, correctly. |
| Prop 5.3 (678–690) | `EQ1Statement` (i),(ii) | Match ("arbitrary ε and any w", ℝ≥0∞ w). |
| Prop 5.6 (725–734) | `forced_endpoint_mono` (d427735) | Match. ∀δ∈[0,1), w∈(0,1), ε≥(1−δ)/2, ∃π,μ,ν with: μ, ν measure kernels; μ and π full support; ThresholdHalf; dominance with ofReal w; ∃h with ν-mass 1 and evidence <1; global ε-optimality; non-ties at every history of infinitely many depths; S_{e_j+1}=j+1. Every conjunct of EQ2 is kept, as the text says. Note: AUDIT4 audited the **57953b6** version, so the final statement had no independent audit before this report (NIT-10). |
| Thm 5.5 (714–718) | `endpoint_rate` | Match: c·k/log(k+2) for k≥K; δ=0 ⇒ S_k=k. |
| Thm 6.3 (827–841) | `oracle_conditional_nonneg` | Match. It is `OLCondStatement` with 0≤δ; the constants are identical. |
| Thm 6.11 (I) (980–985) | `literal_bridge` | Match: KFG → ∀ rational 0≤δ<1, LitBridge δ ∧ ReflectiveBridge δ. |
| Thm 6.11 (II) (986–995) | `literal_headlines_nonneg` | Match: O reflective and step reflective; A with outProb sum 1; replay, below-threshold and above-threshold laws on completed kernels; global optimality under ζ^O; (a) for s with hm(s)=1 and t∈(0,1)∩ℚ; (b) the bound with wt(M_{[],½}) = 2^{-(code+1)}. |
| Thm 6.14 (1088–1102) | `TSampEpsStatement`, `TSampStatement` | Match (ε≥0, global ε-optimality, target bounds at every h, `Valid` = reward consistent, `SO` = interior constants of a.s.-halting machines of S). |
| Thm 6.15 (i) (1113–1118) | `sampler_literal_teps` | Match. ∃O, cr, A, S (SamplerTargetEps copy) with Optimal, equal evidence, ∀ε≥0 the hit including mass 1 under the hard-coded target opponent. |
| Thm 6.15 (ii) (1119–1124) | `sampler_literal_tsamp` | Match. Separate ∃ on the SamplerTarget copy (field transport `transportT`); hit at ε=0 without the hard-coded-opponent clause, and the set equality. The text correctly says that the triples need not coincide and that (ii)'s hit lacks the clause. |
| Thm 7.3 (1304–1314) | `LowerStatement` | Match on the energy identity and the evidence values. "Gap is 1 at every history of actual play of depth <J and 0 afterwards, **and hence** energy = …" reverses the logic. Lean states the energy identity. The pointwise gap follows from it on paper, because g∈[0,1] (NIT-4). |

Abstract, Contributions and Results bullets against the statements:
- Items (i)–(v) of the abstract are accurate.
- Contribution (4) is accurate: "only instance … modulo KFG".
- One over-reach is in the Results bullet (236–238) and in Fig. 1 (1223–1224): see MINOR-3.

Status tags:
- Every [L]/[L|KFG] tag is correct. Thms 6.10 and 6.12 correctly carry no premise (∀O). Prop 6.8 (a),(b) are
  mixed [L]/[L|KFG], which is correct.
- Every [P] item is listed in C9. The §10.3 extension is [P] through "None of them is part of a Lean statement"
  (1710), which is correct.

Novelty claims vs PRIOR_WORK_AUDIT_V02:
- Consistent throughout.
  - Thm 4.1 count bound: partially known (FL92/Gos11).
  - Thm 4.4, Prop 5.3, Thm 7.1: partially known, with the new parts named exactly as in audit §2.1, §2.5, §2.8.
  - Cor 4.2, 4.5, 7.2(ii): implied by merging plus the local inequality.
  - Cor 4.6: implied by 4.4(ii).
  - Thm 5.2: new, elementary, one line from Prop 5.3(i).
  - 5.4, 5.5, 5.6 and the table: new.
  - Thm 7.3: new, elementary.
- Jordan is restricted to "myopic". Nac97 p. 285 is cited. LH14 is Lattimore–Hutter.
- No KNOWN verdict is hidden.
- Small mismatches are in NIT-1 and NIT-2.

---

## 3. Findings

### MAJOR

**MAJOR-1. The Lean artifact cannot be located (l.1466–1480, 1740–1786, 712, 1347–1348).**
- The paper cites commit `d427735` "of the formalization repository" and log paths `checks/…`. It also says
  "kept with the sources" and "kept with the formalization".
- It gives no URL, DOI, or arXiv ancillary-file statement.
- An arXiv reader therefore cannot check any [L] claim, and the whole status-tag system rests on those claims.
- The `checks/` logs live in a different repository (the research repo) from the Lean code (experiment-workspace).
  The phrase "the directory `checks/` of the sources" is therefore ambiguous even for someone who has both.
- Fix:
  - Publish the Lean project at d427735, with `VerifyPaper3.lean`, `VerifyKnifeEdge.lean`, the lake manifest and the
    logs. Use a public Git repository plus a Zenodo DOI, or arXiv ancillary files.
  - Add a "Code availability" sentence with the link and the exact command
    (`lake build && lake env lean VerifyPaper3.lean`).
  - Ship the numerical check of Thm 5.4 (l.712) and the prior-work audit (l.1347) with it, or drop those references.

**MAJOR-2. AI involvement is not disclosed (l.272–277, 1561–1568, 1743–1774).**
- The paper says the proofs were found by "automated proof search" and that statements were compared by "reviewers
  who did not write the proofs", in "three rounds" plus "two adversarial reviews".
- The project records (REDTEAM_FABLE_HIGH.md, REDTEAM_OPUS_V02.md, this report) show that the adversarial reviews,
  and as far as the records show the statement audits, were done by AI models.
- "Reviewers" will be read as humans. arXiv's policy expects substantive generative-AI use to be reported. The
  author remains responsible for the content.
- Fix (text only):
  - Say what the automated proof search is (an LLM-based agent with kernel checking).
  - Say that the statement audits and adversarial reviews were done by AI models, and what the human author checked
    personally.
  - Disclose AI assistance in drafting, if any.
  - None of this weakens the [L] guarantees, which rest on the kernel. It does change how readers weigh the "statement
    matches text" assurance, which is exactly the part the kernel cannot check (l.1562–1563).

### MINOR

**MINOR-1. §10.3 omits a fact the extension needs (l.1711–1725; V02 MINOR-11 partly open).**
- To run the proof of Thm 6.11(a) under an arbitrary step RO O′, the completed kernels K^{O′}_{M_{s,t}} must satisfy
  the replay and threshold laws for π_A **under O′**.
- F1 says only that M_{s,t} does not depend on O.
- Add (F4): "M_{s,t} replays s, queries (A, enc h, t) and outputs the complement. Because A halts almost surely
  under every step RO (Thm 6.10), λ̄^{O′}_A = π_A, so the threshold laws hold under every step RO, and M_{s,t} halts
  surely."
- Optionally, a ∀O Lean variant of `literal_headlines_nonneg` would turn the paragraph into [L|KFG]-free [L].

**MINOR-2. The bibliography entry MNWH25 is wrong (l.1930–1933).**
- arXiv:2511.22226 has 13 authors: Meulemans, Nasser, Wołczyk, Weis, Kobayashi, Richards, Lajoie, Steger,
  **Hutter (9th)**, Manyika, Saurous, Sacramento, Agüera y Arcas.
- The full title is "Embedded Universal Predictive Intelligence: a coherent framework for multi-agent learning".
- The entry lists Hutter 4th and truncates the title. The key "MNWH" encodes the wrong order.
- Fix: "A. Meulemans, R. Nasser, M. Wołczyk, et al., *Embedded universal predictive intelligence: a coherent
  framework for multi-agent learning*, arXiv:2511.22226, 2025."
- Checked and correct:
  - Kus26: Damini Kusum, sole author, 10 Nov 2026.
  - WHLT25: single version v1, 22 Aug 2025; authors and title correct.
- Every other entry is plausible and agrees with PRIOR_WORK_AUDIT_V02 §6:
  - venues, volumes and pages of BD62, Car19, CK11, dMU21, FTC15, Fan52, FY01, FK93, FL92, Gli52, Gos11, GT08, Har73,
    Hut03, Jor93, Kak41, KL93, KL94, Kal21, LH14, LH15, Lei16, LTF16, Mathlib, Nac97, Nac05, Nog15, Nor22, Pin64,
    San98;
  - dMU21 omits the LNCS volume, which the audit left UNVERIFIED.
- All 39 `\cite` keys resolve. No bibitem is uncited. Every `\ref` resolves.

**MINOR-3. "Same-oracle" is over-stated in the summaries (l.236–238, Fig. 1 l.1223–1224).**
- "the moving target, with the exact set of constant values that same-oracle samplers can force, holds for the
  literal agent".
- Rem 6.16(4) and AUDIT4 note that S is an abstract witness: its machines are not shown to be O-machine codes, and
  `SO S` is "samplable by machines **of the exhibited S**". The theorem text is careful; the summary is not.
- Fix: "…the set of constants samplable in an exhibited sampler algebra with the literal evidence (Remark 6.16(4))…".

**MINOR-4. Provenance details are inaccurate or incomplete (l.1474–1480, 1761–1765, 1776–1786).**
- (a) "the five declarations of the final commit d427735": per HANDOFF §5 these five were added at **57953b6**. At
  d427735 only `forced_endpoint_mono` changed.
- (b) "the same clean-clone replay passed at two earlier commits … In all three" omits replay #3 at 57953b6
  (`checks/cleanreplay_57953b6_*`, 6439 jobs, 174 s). There were four passing replays.
- (c) "rebuilds every project module (6439 build jobs)" reads as 6439 jobs rebuilt. The log shows about 155 project
  jobs built, from 6284/6439 onward; the rest were replayed from cache. Write "6439 jobs in the build graph, of which
  the project modules were rebuilt".
- (d) The knife-edge log cited is `checks/verify_knifeedge.log`. The d427735 replay log is
  `checks/cleanreplay_d427735_verify_knifeedge.log`; cite that one.
- Checked and correct:
  - 57 commands in `VerifyPaper3.lean`; the list in the d427735 verify log matches it exactly.
  - 11 + 46 split.
  - 56 at e3b4a56 and 59 at a459ac4, each including the 7 knife-edge declarations.
  - 6425 and 6431 jobs.
  - Standard axioms only, with no `sorryAx` in any log.

**MINOR-5. The source probably will not compile on arXiv (l.1, 8–10).**
- The preamble requires XeLaTeX (`fontspec`, `\setmonofont`). arXiv's AutoTeX historically does not support
  XeLaTeX/fontspec, and arXiv does not accept a TeX-generated PDF without its source.
- `fontspec` is used only for the monospace font, so drop it (e.g. `\usepackage[T1]{fontenc}` plus `inconsolata`) and
  test with pdfLaTeX.
- While doing that, strip the internal comments: l.1–2 ("Baseline: forced_mixing_preprint.tex") and l.1572
  ("Source: AUDIT4_LATE_DECLS.md …"). arXiv publishes the source.

### NIT

1. Table 3, Thm 4.1 row (l.1366) cites "[Gos11, Lemmas 4–5]". Everywhere else, and in the audit, it is "Lemmas 3–5".
2. Table 3 has no rows for Prop 6.2, Thm 6.14 or Thm 6.15, and the Lemma 3.1 row sits among the §6 rows (l.1371).
   Add the rows ("formalization; no prior statement found") and move Lemma 3.1 to the top.
3. The reading-depth list (l.1350–1352) leaves out:
   - San98, read in its working-paper version;
   - FK93 and Har73, abstract or metadata only (audit §0).
   Add them, because O10 claims that it lists the gaps.
4. Thm 7.3 (l.1308–1311): state the energy identity as the Lean content. Then derive "gap 1 on actual play at depth
   <J, 0 afterwards" from it and g∈[0,1] ([P], one line), instead of "…and hence".
5. l.345–346: the list of witnesses shown to be globally optimal omits Prop 5.6.
6. l.1705: "any oracles O_n→O" should read "any step reflective oracles O_n→O". The rigidity argument uses the
   step-reflective structure of O_n.
7. Notation: k_{s,t}(u) in the Thm 6.6 sketch (l.878) clashes with the horizon k.
8. l.1130: "the instance of Theorem 6.10 (\stK sampler_literal)". `sampler_literal` combines KFG with Thm 6.10.
   Write "obtained from KFG and Theorem 6.10".
9. Intro length (V02 MINOR-10 leftover): "Results" (202–244) repeats Contributions (149–185) almost item for item.
   Merge them, or cut Results to pointers. Also, the date line reads "release draft v0.2". For arXiv, use "v1,
   December 2026".
10. §9.3 (l.1573–1580): say that the restored `forced_endpoint_mono` (d427735) was re-compared after AUDIT4. This
    report does that and finds a match (§2). The current text implies that AUDIT4 covered the final statement, but
    AUDIT4 audited the 57953b6 version.

---

## 4. Internal consistency
- Cross-references:
  - All `\ref`s resolve.
  - Theorem numbers in the text match the PDF.
  - Fig. 1 boxes agree with the tags (dashed = no premise: Thms 6.10, 6.12 and the abstract layer).
  - C9 lists every [P] item I found: Cor 4.6; the Thm 5.1 count; Rem 4.3; the table top-left cell; the no-grid
    reading; the uniform-π claim; the Markov step; the Thm 6.6 sketch; §10.3.
- Hashes:
  - fc4f59e5 (Mathlib), d427735, a459ac4, e3b4a56 and 4151aa5 all agree with HANDOFF.
  - 57953b6 is missing from the paper (MINOR-4b).
- Log paths cited in the paper all exist (`checks/cleanreplay_d427735_{build,verify,time}.log`,
  `checks/verify_knifeedge.log`).
- Declaration names in Table 4 all appear in `VerifyPaper3.lean`.
- KFG premise column: correct, including Prop 6.17(a),(b) and Thm 6.15.

## 5. Paper-only proofs re-checked
- **Cor 4.6.** Correct: ThresholdHalf gives z=½ at non-ties, so (b/2−ε)²·NT ≤ [bz−ε]₊².
- **Thm 5.2 one-liner (l.666–668).** Correct. At ε=b/2, [b(½+|p−½|)−b/2]₊² = b²|p−½|². The right side is 0 at
  w=1, so p=½ on every history with positive π×ν probability, which is exactly the stated support condition.
- **Uniform strategy cannot serve as π (l.889–895).** Correct.
  - thr([],⅓) plays column 0 everywhere when p≡½.
  - Ev(h_n) along the all-(0,0) path is nonincreasing and ≥ wt>0, so Ev(h_{n+1})/Ev(h_n) → 1.
  - Hence the normalized value of "always 0" from h_n tends to 1 > ½, and the uniform policy gets ½ under every
    predictive.
  - h_n has positive evidence, so global optimality fails.
- **Thm 5.1 count (l.641–651)** and the **top-left table cell**: correct (unchanged from V02).
- **E1 non-vacuity side remark (l.674–676).** Correct: ν≡0 is a valid C_{1/2} at ties, and the gap ½ > b/2 = ¼.
- **§10.3 rigidity.** Correct for step-reflective O_n (NIT-6). The interior answer forces θ=½. The extension to every
  O is sound once (F4) is added (MINOR-1).
- **Rem 7.4(2) Markov step and the Thm 7.3 order comparison (l.1319–1321).** Correct: log(1/(w₁w₂)) = 2J log 4.

---

## (a) Verdict

**Release as an arXiv preprint after the listed fixes.** No mathematical or Lean-statement error remains. The two
MAJORs are disclosure and access problems, and each is a few sentences plus uploading the artifact. MINOR-5 may block
the arXiv upload mechanically. Everything else is polish.

## (b) Prioritized fix list
1. **MAJOR-1.** Publish the Lean artifact (repo/DOI or arXiv ancillary files) at d427735 with the logs. Add a
   code-availability paragraph with the build and verify command.
2. **MAJOR-2.** Disclose that the proof search was LLM-based and that the statement audits and red-team reviews were
   done by AI models. State what the author verified personally. Disclose drafting assistance, if any.
3. **MINOR-5.** Make the source compile with pdfLaTeX (drop fontspec), and strip the internal `%` comments.
4. **MINOR-2.** Correct the MNWH25 authors and title.
5. **MINOR-1.** Add fact (F4) on the threshold codes under every step RO to §10.3.
6. **MINOR-3.** Qualify "same-oracle samplers" in the Results bullet and Fig. 1.
7. **MINOR-4.** Fix the provenance details: the five declarations came at 57953b6; four replays; the job-count
   wording; the knife-edge log path.
8. NITs 1–10. Priority: NIT-10 (re-audit sentence for the final `forced_endpoint_mono`), NIT-4 (Thm 7.3 logic
   order), NIT-1/2/3 (audit table and reading-depth list).
