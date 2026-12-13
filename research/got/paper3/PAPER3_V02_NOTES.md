# Paper 3 v0.2 — draft notes

Files: `paper3_v0_2.tex` (new), `paper3_v0_2.pdf` (23 pages, builds with `/opt/homebrew/bin/tectonic paper3_v0_2.tex`,
no errors, no overfull boxes, no undefined references). Baseline `forced_mixing_preprint.tex` is untouched.
Lean state described: experiment-workspace `a459ac4`, 59 `#print axioms` (`checks/verify59.log`); clean-clone replay
only at `e3b4a56` (56 declarations).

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
| Thm 5.2 | E1 | L (no Lean NV) | `Paper3.EqualityBoundary.equality_w_one` (iii) |
| Prop 5.3 | TILT, E1+; a.s. p→½ | L | `equality_w_one` (i),(ii); `path_measure_corollaries` (d) |
| Thm 5.4 | E2 (abstract witness) | L | `Paper3.ForcedEndpoint.forced_endpoint` |
| Thm 5.5 | E+ rate Ω(k/log k) | L | `Paper3.EndpointRate.endpoint_rate` |
| Table 1 | truth table | L cells + two P monotonicity steps | as cited in the cells |
| Prop 6.2 | interface consistency | L | `OracleLayer.semantic_interface_consistent` |
| Thm 6.3 | headlines under a threshold semantics (0<δ) | L | `OracleConditional.oracle_conditional`; existential form `conditional_headlines` |
| Thm 6.6 | S1: KFG ⇒ SB(δ), real δ | L\|KFG | `Paper3.SemanticBridge.semantic_bridge_of_kfg` |
| Prop 6.8 | S2A, S2B, S2C, S2E | L; existence parts L\|KFG | `Paper3.LiteralS2A.reflective_oracle_exists`, `Paper3.LiteralS2B.step_reflective_exists`, `Paper3.LiteralS2C.completion_sampler`, `Paper3.LiteralS2E.mixture_sampler` |
| Thm 6.10 | S2F optimal agent, mixture prior, rational δ, every step RO | L | `Paper3.LiteralS2F.optimal_agent` |
| Thm 6.11 | literal bridge + literal headlines, MIXTURE-PRIOR VARIANT | L\|KFG | `Paper3.LiteralBridgeFinal.literal_bridge` (via `Paper3.LiteralS2H.literal_bridge_of_agent`, `s2f_for_s2h`), `Paper3.LiteralEndToEnd.literal_headlines` |
| Thm 6.12 | single-component prior λ̄_Q with mixture evidence; optimal agent | L (no premise) | `Paper3.LiteralS2Zeta.single_component_zeta` |
| — | S2 as ordered: estimability, App D | O | — |
| Thm 6.14 | T for every sampler algebra (ε=0 with set equality; ε≥0) | L | `Paper3.SamplerTarget.sampler_moving_target`, `Paper3.SamplerTargetEps.sampler_moving_target_eps`; interface `Paper3.SamplerInterface.sampler_interface_inhabited` |
| Thm 6.15 | T end to end on the literal instance | L\|KFG | `Paper3.LiteralEndToEnd.sampler_literal_teps` (via `Paper3.SamplerLiteral.sampler_literal_of_agent`, `Paper3.LiteralBridgeFinal.{s2f_for_tlit, sampler_literal}`) |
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

## 3. Not resolved, or decided on my own judgement

1. **S2ZETA came in mid-task** (coordinator message). I read `LiteralS2Zeta.lean`, `checks/verify59.log` and the updated
   HANDOFF §1 before adding Thm 6.12. The paper says: single-component part proved in this model; estimability and
   App D open; S2 as ordered still open (partial). It also says three things I could not find as declarations:
   composition with KFG existence, headlines/T restated for the single-component prior, identification of `Q` with
   WHLT's machine. Please confirm these three are really absent.
2. **No reference for KFG.** The rule allowed only references from the baseline or PRIOR_WORK_AUDIT, and neither cites
   Fan/Glicksberg/Kakutani. The theorem is named in prose with no bibliography entry. A citation should be added by
   the author.
3. **"No record of a statement audit" for the three late declarations** (`sampler_literal_teps`, `literal_headlines`,
   `single_component_zeta`). I found no audit file covering them; if one exists, §9.3 should be corrected.
4. **No clean-clone replay at `a459ac4`.** The paper states that the replay is at `e3b4a56` (56 declarations) and that the
   three later declarations are covered only by `verify58.log` / `verify59.log`.
5. **Table 1, bottom-right cell** (ε>b/2, w<1): I filled it with a paper-level monotonicity step (the E2 witness is
   globally (b/2)-optimal, hence ε-optimal for ε>b/2). This is not a Lean declaration and is marked `[P]`.
6. **§10.3 "for every step reflective oracle"**: the red-team's argument that forced ½-ties occur for every step RO
   uses the proof of the literal headlines, while the Lean statement is existential in `O`. The paper marks this
   extension as paper-level.
7. **Description of the S2F agent as "one query (D, enc h, ½)"** is taken from the private lemma `agent_code` in
   `LiteralS2F.lean` and the red-team report; the paper says it is a fact about the proof, not the statement.
8. **Related work for the new results** is written cautiously ("not yet audited", no priority claim). My description of
   KL93 and Nog15 there is at abstract level only, as in PRIOR_WORK_AUDIT.
9. **Prop 6.17 vs WHLT App. C**: the sentence that the free crossing point of a non-halting machine "is noted in
   WHLT App. C" rests on B_BRANCH.md / B0_CONTRACT.md, not on my own reading of WHLT.
10. **Order items not addressed in the paper** (listed as open in §10): Paper-4 reuse of the G1 lemma, the L² triangle
    form of the constant, cross-coverage on distinct-oracle instances, extension of the prior-work audit.
11. **Line counts** of the baseline Lean table were dropped; Table 3 has a premise column instead.
12. **The seven frozen-baseline declarations** (knife-edge draft) are mentioned only as "not used here".
13. Author name, affiliation and e-mail were copied from the baseline.
