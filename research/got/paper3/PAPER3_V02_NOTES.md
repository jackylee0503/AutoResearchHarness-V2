# Paper 3 v0.2 — draft notes

Updated 2026-12-14 (after REDTEAM_OPUS_V02.md and the declarations of 57953b6/d427735). §1 is the history of the first v0.2
draft; §1b lists what changed since; §2 and §3 describe the current state.

Files: `paper3_v0_2.tex`, `paper3_v0_2.pdf` (28 pages, builds with `/opt/homebrew/bin/tectonic paper3_v0_2.tex`,
no errors, no overfull boxes, no undefined references). Baseline `forced_mixing_preprint.tex` is untouched.
Lean state described: experiment-workspace `d427735`, 57 `#print axioms` in `VerifyPaper3.lean`
(`checks/cleanreplay_d427735_verify.log`); the 7 knife-edge declarations are in `VerifyKnifeEdge.lean` (`checks/verify_knifeedge.log`).
Clean-clone replay at `d427735`: PASS, 6439 jobs, 57 + 7 reports, 96 s (`checks/cleanreplay_d427735_*.log`);
earlier replays at `e3b4a56` and `a459ac4`.

Status tags used in the paper: `[L]` Lean declaration, standard axioms; `[L|KFG]` Lean declaration with KFG as a
hypothesis in the statement; `[P]` paper only; `[O]` open.

## 1. Sections changed and why

Section numbers: baseline §§1–6 keep their numbers and the baseline theorem numbers 3.1–3.4, 4.1–4.3, 5.1, 6.1–6.3 are
unchanged. A new §7 (mutual learning) is inserted, so baseline §7/§8/§9 are now §8/§9/§10.

| Section | Change | Reason |
|---|---|---|
| Title, abstract | Subtitle extended. Abstract rewritten: five items; "All results are formalized" removed; "unboundedly many non-tie rounds" is now "expected number … unbounded"; no-finite-grid stated with its hypothesis; KFG named as an explicit premise; item (v) said to be for the mixture prior, rational δ, non-effective oracle; estimability and limit-computability said to be untreated | R2 over-claims 1–4; HANDOFF §4; red-team MAJOR-1 and over-claim 10 |
| §1 | Status-tag legend added. Results bullets: Thm 3.2 summary now has ε<t<1−ε and N(w, max(t,1−t), ε, L); new results listed (E1/E2/E+, F, G1, G3, G2 constant); oracle bullet replaced by the KFG statement. "Verification" paragraph replaced by three stated limits (KFG premise; literal bridge partial; paper-only steps). Novelty paragraph says the prior-work audit was not extended to the v0.2 results | HANDOFF §4 (§1); R2 5, 7, 8; red-team MINOR-11 |
| §2 | `b := 1−δ`; round indexing; `E Σ_{t<k} f(H_t)` defined as the finite `pathSum` recursion; program letter `o` (was `c`, clashing with the cap); which theorems assume vs conclude global optimality | R2 9, 10; ledger §0 |
| §3 | Lemma 3.1 restated (measure-kernel prior; conclusion "h ⊒ s, \|h\|<\|s\|+N, Ev(h)>0"). Thm 3.3: target-free dominance named; κ = min(t,1−t)−ε gives Thm 3.2 exactly. Cor 3.4 is now a Lean statement with its real hypotheses. New Remark 3.5 on non-vacuity (NVA12, NVA12D both degenerate) | R2 table; HANDOFF §4 (§8); AUDIT2; red-team MINOR-6 |
| §4 | Proof outline corrected ((L1) not a Lean conjunct; `actual_play_count` is the counting step; `kl_merge` is post-Pinsker). Cor 4.2 now Lean (path measure). New §4.1: Thm 4.4 (F + G2), Cor 4.5 (a.s.), Cor 4.6 (improved constant, labeled paper-only), Remark 4.7 (NVA3, NVA3F) | HANDOFF §4 (§4); R2; red-team MINOR-8 |
| §5 | Thm 5.1 restated as unbounded expected count; lower bound S_k ≥ ⌊(k−1)/M⌋+1 marked paper-only. New Thm 5.2 (E1), Prop 5.3 (TILT, E1+, a.s.), Thm 5.4 (E2), Thm 5.5 (E+). New Table 1 (truth table) and a paragraph on strict/weak inequalities. "ε=(1−δ)/2 is open" removed; same-oracle sharpness stated OPEN | HANDOFF §4 (§5); R2 4, 11; red-team MINOR-11 |
| §6 | Rewritten. `ReflectiveBridge` called "semantic bridge" SB(δ). Def 6.1 laws stated by length. Citation chain (i)–(iv) removed. New: KFG definition; Thm 6.6 (S1); machine model; Def 6.7; Prop 6.8 (S2A/B/C/E) with Remark 6.9 that these are not a Lean dependency chain; Thm 6.10 (S2F); Thm 6.11 (literal bridge + literal headlines); Thm 6.12 (S2ZETA, added after the coordinator's update); Remark 6.13 (nine limits); sampler algebra; Thm 6.14 (TSAMP/TEPS); Thm 6.15 (end-to-end T); Remark 6.16 (six limits); Prop 6.17 (B-a, B-L) with the "only distinct oracles" caveat; Figure 1 (assumptions diagram) | HANDOFF §2, §4 (§6), §6b; AUDIT3; red-team MAJOR-1, MAJOR-2, MINOR 1–5, 9, 10, 13, 14 |
| §7 (new) | Thm 7.1 (G1 with 2(b²+b⁻¹)), Cor 7.2 (counts, a.s.), Thm 7.3 (G3), Remark 7.4 (scope limits) | HANDOFF §1, §4; red-team MINOR-7 |
| §8 (was §7) | Table 2 extended; Thm 6.3 row cites App. C instead of Thm 11; new paragraphs on merging/mutual learning (KL93, Nog15) and on non-uniqueness (WHLT App. C); new rows marked "not yet audited" | HANDOFF §4 (§7); R2 12; red-team MINOR-11 |
| §9 (was §8) | Commit/log paragraph (59 at `a459ac4`; clean replay at `e3b4a56` with 56; three later declarations not clean-replayed). Table 3 (longtable) with all declarations. Gate description states the manual `verify-root` passes and the resumed batches. Caveats C1–C9 | HANDOFF §5, §6b; red-team over-claims 4–6 |
| §10 (was §9) | Fate of the four v0.1 open problems; open list O1–O11; §10.3 next obstruction with the ruled-out generic-O route | HANDOFF §4 (§9), §6; red-team MAJOR-3 |
| Bibliography | Unchanged (same 15 entries as the baseline) | no new references allowed |

## 1b. Changes on 2026-12-14 (Opus red-team MINOR-3..13, NIT-1..11; new declarations)

Theorem numbers shift by one in §5 after Thm 5.5 (new Prop 5.6); §6 and §7 numbers are unchanged. Appendix A is new.

| Where | Change | Source |
|---|---|---|
| Abstract | "rooted at"; witnesses (plural) and `c₀·k/log(k+2)`; item (v) rational 0≤δ<1; "as a whole remains open" | NIT-1,2,3; §1.2; `literal_headlines_nonneg` |
| §1 | New "Contributions" paragraph (four items by weight; says non-degenerate satisfiability of Thm 3.2 rests on the KFG-conditional literal instance). Tag legend shortened; "weaker theorem never closes…" removed. "Verification" replaced by "Provenance and limits" | MINOR-8, MINOR-10 |
| §2 | pathSum / path-measure agreement stated as a proof fact of `path_measure_corollaries` | MINOR-5 |
| §3 | cap is `γ` (was `c`); remark after Cor 3.4 now says the literal agent gives the *conclusion* (paper one-liner) | NIT-4, MINOR-4 |
| §4 | Rem 4.7 quotes the Lean conjunct ρ(1\|[])≠½ | NIT-8 |
| §5 | `S_k ≥ …` for k≥1; Thm 5.2 non-vacuity is Lean (`equality_w_one_nonvacuity`, degenerate); rate constant `c₀`; new Prop 5.6 (`forced_endpoint_mono`; at d427735 it keeps every conjunct of Thm 5.4); Table 1 bottom-right is [L], top-left arithmetic marked [P]; threshold paragraph rewritten | NIT-7, MINOR-2, NIT-1, new decls, red-team §2.1 |
| §6 | Thm 6.3 and Thm 6.11(II) for 0≤δ<1 (`oracle_conditional_nonneg`, `literal_headlines_nonneg`); Rem 6.13(9) deleted; "uniform positive floor" reworded; uniform-strategy claim tagged [P] with a proof sentence; output bit `i`, crossing point `θ`; "need not commute", fn. 9 quoted; Thm 6.15 has parts (i) TEPS hit for ε≥0 and (ii) both TSAMP conclusions at ε=0 (`sampler_literal_tsamp`), stated as two existentials on two interface copies; Rem 6.16(4),(6) extended (abstract S; ½ ∈ S_O); Prop 6.17(a) "with probability 1"; App. C attribution also cites WHLT §4; Fig. 1 boxes updated | MINOR-1,3,12; NIT-4,5,6,10; new decls; AUDIT4 |
| §7 | round index `j` (was `t`); G3 parameter `J` (was `N`) | NIT-4 |
| §8 | "forced, under the dominance hypotheses of Thms 3.2 and 4.1"; merging paragraph cites KL94, San98 as unchecked; `% TODO-PRIORWORK` markers | NIT-9, MINOR-9, MINOR-13 |
| §9 | 57 declarations at `d427735` (11 from v0.1, 46 new), replay sentence with Mathlib-reuse disclosure; Table 3 has the five new declarations; §9.3 is a short "What was checked, and by whom" with the AUDIT4 outcome; C1 and C9 updated | MINOR-6,7,8; new decls |
| §10 | "Release gates" bullet, contract paragraph and "Release status" subsection deleted; O6 no longer asks for an E1 instance; §10.3 states construction facts (F1)–(F3) and covers δ=0 | MINOR-8, MINOR-11 |
| App. A (new) | Artifact and provenance: acceptance checks, deviations, audits, replay history, the seven unrelated declarations | MINOR-8 |
| Bibliography | Sorted by author. `Hut05` split into `Hut03` (IEEE paper) and `Hut05` (book). Added `Car19`, `KL94`, `San98` with only the details given in the red-team report. KFG entries (`Kak41`, `Fan52`, `Gli52`, `AB06`) were added earlier | NIT-6, MINOR-9 |

## 1c. Prior-work integration (PRIOR_WORK_AUDIT_V02.md), 2026-12-14

| Where | Change |
|---|---|
| Abstract | count bound of (ii) and energy bounds of (iv) called explicit-constant analogues of known one-sided bounds |
| §1 | Jordan restricted to myopic players (attribution via FY01). Contributions (2), (3) say "partially known" and credit FL92, Gos11 Lemmas 3–5, Hut03 Thm 4(i). "What is and is not new" is now a three-way list (new / partially known / corollaries); the occupation-count novelty claim is withdrawn |
| §2 | LH14 (Lattimore–Hutter) cited for existence of optimal policies |
| §4 | (L3) cites Hut03 Thm 1, Gos11 Lemmas 3–4, Pin64, CK11; Kal21 for Ionescu–Tulcea (no theorem number); Rem 4.3 rewritten (Thm 4.1 partially known); credit paragraph after Thm 4.4 (Hut03, Gos11, Lei16; new: 1/(2b), fair-coin pull); Cor 4.5 implied by merging + local inequality; Cor 4.6 implied by Thm 4.4(ii) |
| §5 | Thm 5.2: one line from Prop 5.3(i), elementary; Prop 5.3: known technique, new contrast size vs number |
| §7 | Thm 7.1 partially known (Gos11 Lemma 4 one-sided, Hut03); Cor 7.2(i) same form as FL92/Gos11, (ii) implied by KL93 + local inequality |
| §8 | Reading depth of the sources stated; Table 2 rows rewritten with the audit's verdicts; Indifference paragraph: Jordan "myopic", Nac97 p.285 knife-edge example, Har73, FK93; Merging paragraph: KL94, San98, FL92, Gos11, Hut03, GT08 (abstract only), LH15 |
| §10 | O10: GT08 not read in full, Jor93 full text unread, FL92/KL94 abstract or secondary |
| Bibliography | 35 entries. Added Gos11, FL92, Har73, FK93, Kal21, Pin64, CK11, dMU21 (no LNCS volume), LH14, LH15, Lei16, GT08; Car19, KL94, San98, Nor22, Hut03 completed from the audit. Not added: Sor99, RH08 (optional; content second-hand or abstract only) |

## 1d. Final revision (REDTEAM_OPUS_FINAL.md), 2026-12-14

Release copy: `paper3_arxiv.tex` / `.pdf` = `paper3_v0_2.tex` with every `%` comment line stripped (28 pages).

| Item | Change |
|---|---|
| MAJOR-1 | "Code and data availability" paragraph at the end of §1 (Lean repo `reflective-bayesian-play-lean`, tag `paper3-v0.2`, commit d25fee2 = lean_proj d427735; logs and reports in `AutoResearchHarness-V2`, branch `phase2-walking-skeleton`, `research/got/paper3/`); `checks/...` paths declared relative to that directory; "kept with the sources/formalization" replaced by file names |
| MAJOR-2 | Unnumbered section "Use of AI and the author's role" right after the abstract; repeated briefly in Appendix A; "reviewers"/"audit" wording changed to AI-model reviewers in §1, §8, §9.3, App. A |
| MINOR-1 | §10.3 fact (F4): threshold codes obey their laws under every step reflective oracle. Confirmed in `LiteralS2H.lean` (`s2h_threshold_machines` is ∀O, ∀cr, ∀A; the code is `program A t bits`, independent of O; one query then complement) |
| MINOR-2 | `MNWH25` → `MNW25`: "Meulemans, Nasser, Wołczyk, et al.", full title (from the red-team's check of the arXiv page) |
| MINOR-3 | "same-oracle" qualified in the Contributions item, Thm 6.15(i), Fig. 1, and the sentence after Thm 3.3 |
| MINOR-4 | five declarations added at 57953b6, d427735 final; four replays listed; "6439 jobs in the build graph"; knife-edge log is `cleanreplay_d427735_verify_knifeedge.log` |
| MINOR-5 | `fontspec` removed; `fontenc` T1 + `inputenc` utf8 + `lmodern`. No non-ASCII characters in either file. pdfLaTeX itself was not available on this machine, so only Tectonic was run |
| V02 MINOR-10 | "Results" list deleted; its pointers folded into the four Contributions items |
| NIT-1..10 | Lemmas 3–5; Table 2 rows for Prop 6.2, Thms 6.14, 6.15 and Lemma 3.1 first; reading-depth list (San98 WP version, FK93, Har73); Thm 7.3 states the energy identity, pointwise gap is a [P] one-liner (added to C9); Prop 5.6 in the global-optimality list; "step reflective oracles O_n"; `y_{s,t}(u)`; "obtained from KFG and Thm 6.10"; date "v1"; §9.3 says the restored `forced_endpoint_mono` was re-compared in the third review |

## 2. Claims, status, Lean names

Lean names were read in the sources (`lean_proj/VerifyPaper3.lean` and the modules under `Library/GrainOfTruth/Games/`).
Baseline declarations are in namespace `GrainOfTruth.Games`.

| Paper item | Claim | Status | Lean declaration |
|---|---|---|---|
| Lemma 3.1 | deterministic-cap collapse | L | `DetCapCollapse.det_cap_collapse` |
| Thm 3.2 | forced exact mixing | L | `ForcedMixing.forced_mixing` |
| Thm 3.3 | moving target (abstract) | L | `MovingTarget.moving_target` |
| Cor 3.4 | no finite grid | L | `NoFiniteGrid.no_finite_grid` |
| Remark 3.5 | NV for 3.2/3.3 (degenerate, incl. δ>0) | L | `ForcedMixingNV.two_component_nonvacuity`, `Paper3.ForcedMixingNVDiscount.two_component_nonvacuity_discount` |
| Thm 4.1 | non-tie count, constant b²+b⁻² | L | `ActualPlayTie.actual_play_tie` (+ `ActualPlayMerge.kl_merge`, `ActualPlayLocal.actual_play_local`, `ActualPlayCount.actual_play_count`) |
| Cor 4.2 | a.s. finitely many non-ties | L | `Paper3.PathMeasure.path_measure_corollaries` (a) |
| Remark 4.3 | qualitative part is a corollary of merging | P | — |
| Thm 4.4 | F: (i) E ΣD² ≤ ln(1/w)/(2b); (ii) b²+b⁻¹; (iii) 1+b⁻³ | L | `Paper3.StoppingEnergy.stopping_energy`; older constants `Paper3.FairResponse.fair_response`; `Paper3.EnergyBound.energy_bound` |
| Cor 4.5 | a.s. fair response | L | `Paper3.PathMeasure.path_measure_corollaries` (b),(c) |
| Cor 4.6 | Thm 4.1 with b²+b⁻¹ | P (from two Lean statements) | none; uses `stopping_energy` (ii), `Paper3.FgCorollaries.fg_corollaries` (a) |
| Remark 4.7 | NV for 4.1, incl. forced non-tie | L | `Paper3.TieNonVacuity.tie_nonvacuity`, `Paper3.TieForcedNV.tie_forced_nonvacuity` |
| Thm 5.1 | ε>b/2: unbounded expected count at w=1 | L (explicit lower bound P) | `ActualPlaySharp.actual_play_sharp` |
| Thm 5.2 | E1 | L; NV in Lean (degenerate) | `Paper3.EqualityBoundary.equality_w_one` (iii); `Paper3.EqualityBoundaryNV.equality_w_one_nonvacuity` |
| Prop 5.3 | TILT, E1+; a.s. p→½ | L | `equality_w_one` (i),(ii); `path_measure_corollaries` (d) |
| Thm 5.4 | E2 (abstract witness) | L | `Paper3.ForcedEndpoint.forced_endpoint` |
| Thm 5.5 | E+ rate Ω(k/log k) | L | `Paper3.EndpointRate.endpoint_rate` |
| Prop 5.6 | E2 for every ε ≥ b/2 (all conjuncts of Thm 5.4 kept) | L | `Paper3.ForcedEndpointMono.forced_endpoint_mono` |
| Table 1 | truth table | L cells; top-left arithmetic P | as cited in the cells |
| Prop 6.2 | interface consistency | L | `OracleLayer.semantic_interface_consistent` |
| Thm 6.3 | headlines under a threshold semantics (0≤δ<1) | L | `OracleConditional.oracle_conditional_nonneg`; with 0<δ `oracle_conditional`; existential form `conditional_headlines` |
| Thm 6.6 | S1: KFG ⇒ SB(δ), real δ | L\|KFG | `Paper3.SemanticBridge.semantic_bridge_of_kfg` |
| Prop 6.8 | S2A, S2B, S2C, S2E | L; existence parts L\|KFG | `Paper3.LiteralS2A.reflective_oracle_exists`, `Paper3.LiteralS2B.step_reflective_exists`, `Paper3.LiteralS2C.completion_sampler`, `Paper3.LiteralS2E.mixture_sampler` |
| Thm 6.10 | S2F optimal agent, mixture prior, rational δ, every step RO | L | `Paper3.LiteralS2F.optimal_agent` |
| Thm 6.11 | literal bridge + literal headlines, MIXTURE-PRIOR VARIANT | L\|KFG | `Paper3.LiteralBridgeFinal.literal_bridge` (via `Paper3.LiteralS2H.literal_bridge_of_agent`, `s2f_for_s2h`), `Paper3.LiteralEndToEnd.literal_headlines_nonneg` (rational 0≤δ<1; `literal_headlines` is the 0<δ form) |
| Thm 6.12 | single-component prior λ̄_Q with mixture evidence; optimal agent | L (no premise) | `Paper3.LiteralS2Zeta.single_component_zeta` |
| — | S2 as ordered: estimability, App D | O | — |
| Thm 6.14 | T for every sampler algebra (ε=0 with set equality; ε≥0) | L | `Paper3.SamplerTarget.sampler_moving_target`, `Paper3.SamplerTargetEps.sampler_moving_target_eps`; interface `Paper3.SamplerInterface.sampler_interface_inhabited` |
| Thm 6.15 | T end to end on the literal instance: (i) hit for ε≥0; (ii) hit and set equality at ε=0 | L\|KFG | (i) `Paper3.LiteralEndToEnd.sampler_literal_teps`, (ii) `Paper3.LiteralEndToEnd.sampler_literal_tsamp` (via `Paper3.SamplerLiteral.sampler_literal_of_agent`, `Paper3.LiteralBridgeFinal.{s2f_for_tlit, sampler_literal}`) |
| Prop 6.17 | B-a two distinct step ROs; B-L local modification | L\|KFG | `Paper3.OracleNonUnique.two_distinct_oracles`, `Paper3.OracleLocalMod.local_modification` |
| Thm 7.1 | G1, constant 2(b²+b⁻¹) | L | `Paper3.MutualGeneralBinv.mutual_general_binv`, `Paper3.MutualTwoBinv.mutual_two_binv`; b⁻²: `Paper3.MutualGeneral.mutual_general`, `Paper3.MutualTwo.mutual_two`, `Paper3.MutualFinite.mutual_finite`; `MergeN.kl_merge_n` |
| Cor 7.2 | exceedance counts (MP, library class), a.s. g→0 (MP only) | L | `Paper3.FgCorollaries.fg_corollaries` (b)–(d) |
| Thm 7.3 | G3 lower family | L | `Paper3.MutualLower.mutual_lower`, `Paper3.MutualLowerPinned.mutual_lower_pinned` |
| §10.3 | B1 persistent mismatch regret | O; generic-O route ruled out (P argument) | — |
| §5 end | sharpness among same-oracle strategies | O | — |

Red-team caveats and where they appear: NVA12D degenerate → Remark 3.5, C1. TEPS depth bound contentless → Remark 6.16(1),
C2 (the clause is omitted from the paper statements and this is said). LitBridge does not assert that threshold machines
halt → Remark 6.13(5), C3. G1 finite-game restrictions → Remark 7.4, C4. B-a claims only distinct oracles → text after
Prop 6.17, C5. Model copies not linked (MAJOR-2c) → Remark 6.9, C6. Existential `conditional_headlines` (MAJOR-2b) → §6.1, C7.

## 3. Open points (current)

Resolved since the first draft: KFG is cited (Kak41, Fan52, Gli52, AB06); the clean replay exists at the final
commit; Thm 6.15's set equality, Thm 6.3/6.11 at δ=0, the Thm 5.2 instance and the Table 1 bottom-right cell are
Lean declarations; the late declarations have a statement audit (`AUDIT4_LATE_DECLS.md`: none misstated or vacuous;
three caveats; two stated in the paper, the third resolved in Lean at d427735); the seven knife-edge declarations are out of `VerifyPaper3.lean`.
The red-team confirmed: the three S2ZETA absences (composition with KFG existence, headlines/T for the
single-component prior, identification of Q with WHLT's machine); the §10.3 argument; the one-query form of the S2F
agent; the App. C attribution.

Still open:

0. **pdfLaTeX not tested** (no binary here); **the public repositories and the tag `paper3-v0.2` must exist and
   contain the cited files** (`PRIOR_WORK_AUDIT_V02.md`, `AUDIT4_LATE_DECLS.md`, `REDTEAM_OPUS_FINAL.md` and
   `checks/cleanreplay_{57953b6,d427735}_*` were untracked or new when this was written). The model names in the AI
   disclosure are as given by the coordinator and were not checked against run logs. The body still says "v0.1" /
   "v0.2" for the two stages of the work; only the date line says "v1".

1. **Prior work**: Gossner–Tomala 2008 body unread (medium risk for Thm 4.4(i), 7.1); Jordan 1993 full text
   unread; FL92, KL94 abstract or secondary only. Stated in O10 and §8.
2. **Unverified bibliographic details left out on purpose**: Ionescu–Tulcea theorem number in Kal21; LNCS volume of
   dMU21.
3. **AB06 corollary number** (Cor. 17.55 in the red-team's copy) is not confirmed; the paper cites Ch. 17 only.
4. **Thm 5.2 is still called a theorem** although the audit suggests demoting it to a corollary of Prop 5.3(i);
   the text says it follows in one line.
5. **Notation (NIT-4)**: left as is. `c` now only means the column action (the cap is `γ`, the rate constant `c₀`,
   the crossing point `θ`), and the target function `t(h)` deliberately generalizes the threshold `t`.
6. **Restructuring for a journal** (red-team §6): §6 is still about twice as long as §3; only the intro, §9.3 and
   §10 were condensed.
7. **Order items not in the paper**: Paper-4 reuse of the G1 lemma (internal). The L² triangle form and
   cross-coverage are in O9.
8. Author name, affiliation and e-mail are copied from the baseline.
