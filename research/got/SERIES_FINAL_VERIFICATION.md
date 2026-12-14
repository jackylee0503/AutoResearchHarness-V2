# Series final verification plan (Papers 1–3), 2026-12-14

The goal is that each preprint is safe to submit to arXiv. Under the May 2026 arXiv policy, an author is banned for a year if a submission contains clear evidence of unchecked LLM output, such as a reference that does not exist, a wrong theorem number, or a claim that the cited source does not make. Every check below exists to rule that out.

## Checks applied to every paper

| # | Check | How |
|---|---|---|
| V1 | Every reference exists, with correct metadata | An independent agent checked each entry against arXiv, DBLP or the publisher (`paperN/CITATION_AUDIT.md`) |
| V2 | Every pinpoint citation (Thm/Prop/Sec numbers) says what we claim | Same agent; it opened each source |
| V3 | Every Lean name the paper cites exists in the public repository | grep against the public repo at the cited commit |
| V4 | The public code builds from a clean clone, and the headline theorems use only the standard axioms | `lake build` plus `#print axioms`; GitHub CI |
| V5 | The cited commit or tag exists publicly | `gh api .../commits/<sha>` |
| V6 | Numeric claims (line counts, job counts, number of theorems) match | Recount |
| V7 | The source compiles with pdfLaTeX (arXiv's default) without Unicode or fontspec errors | Local TeX Live `pdflatex`, run twice |
| V8 | AI-use disclosure and author role are stated identically across the series | The text of the section is the same in all three papers |
| V9 | Series cross-references (each paper cites the others) | bibitems + one paragraph |
| V10 | Typesetting issues (spaces lost inside commands, overfull boxes, inconsistent theorem numbers) | pdftotext + log scan |

## Paper-specific items

- **Paper 1** (computable-grain-of-truth @ f9723ba): V3, V5 and V6 are already confirmed (9,922 lines across the five theorem files, 17,787 lines in total, all Table 2 names present). Still to do: V7 (XeLaTeX → pdfLaTeX), V8 (one-line disclosure → full section), V10 (`lake env lean` rendered without spaces).
- **Paper 2**: **V5 fails.** Commit `e3769f4` exists only in the local repository; GitHub has only f9723ba. The fix is to publish the 16 Paper 2 modules and `VerifyPaper2.lean` to the same repository, tag the result and cite that tag. Also: the Appendix comment labels it "Theorem 3.4", which should be 3.6; V7; V8.
- **Paper 3** (reflective-bayesian-play-lean @ paper3-v0.2): V3–V6 were done in the previous session. Still to do: V1/V2 (re-check of existence for recent arXiv IDs), V9 (no citation of Papers 1 and 2).

## Results

| Check | Paper 1 | Paper 2 | Paper 3 |
|---|---|---|---|
| V1 references exist, with correct metadata | PASS (17/17; one metadata fix: WH25 venue) | PASS (16/16; WH25 venue added) | PASS (35/35, including Kus26 and MNW25) |
| V2 pinpoints / characterizations | Fixed: Nachbar Prop. 4(2) and Rem. 7 were missing or understated, so the novelty claim was narrowed; Norman; WSH13 monotone; LH18 1/9 | Fixed: Rem. 7 had been **reversed**; `oracleSet` was presented as Mathlib's; Lei16 Thm 5.13, FY03, WSH13, LH15/WH25 hell, WHLT §8 Purity | Fixed: FTC15→LTF16 Def. 2; Hut03 Thm 1(i); quote "rO"; WHLT §8; Nachbar WP version; BD62; Norman; MNW25 checked by search only |
| V3 Lean names exist | PASS | PASS | PASS (previous session) |
| V4 clean build + axioms | PASS (7, std axioms) | PASS: 6,232 jobs, 12 declarations, std axioms; CI fails on sorryAx | PASS (previous session; CI) |
| V5 cited commit/tag public | PASS: tag paper1-v1 = f9723ba | **was FAIL (e3769f4 local only)** → now tag paper2-v1 = 552e813, public | PASS: paper3-v0.2; logs at harness tag paper-series-v1 |
| V6 counts | PASS (9,922 / 17,787) | updated to the new build | PASS |
| V7 pdfLaTeX (TeX Live 2026) | PASS: 12 pp., 0 errors, 0 overfull | PASS: 13 pp. | PASS: 29 pp. |
| V8 AI disclosure | added (no models named: the run logs for Paper 1 are not available) | added (GPT-6.2, Claude Opus/Haiku, Gemini, as in the logs) | Gemini/Haiku added, as in the logs |
| V9 series cross-refs | PASS | PASS | PASS |
| V10 typesetting | spaces in commands, title line breaks, PDF metadata, upquote fixed | same + section-title font | same; arXiv abstract 1,520 chars in ARXIV_ABSTRACT.txt |

Independent final read: SERIES_FINAL_READ.md (5 MUST, all fixed; SHOULD items applied; NITs mostly applied, except unifying title case across papers and shortening the Paper 3 title).
