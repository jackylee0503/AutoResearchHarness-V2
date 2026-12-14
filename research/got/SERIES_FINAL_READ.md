# Series final read (Papers 1–3), 2026-12-14

Strict final read before the arXiv submission. No source files were edited. Line numbers
refer to the current `.tex` files:

- `paper1/paper1_preprint.tex` (925 lines)
- `paper2/paper2_preprint.tex` (971 lines)
- `paper3/paper3_v0_2.tex` (2057 lines)

Severity:
- **MUST** blocks submission. A reader can check it and find it false, or it contradicts the paper's own claims or a companion paper.
- **SHOULD** is an amateur tell or an inconsistency that a referee or moderator would notice.
- **NIT** is cosmetic.

Checked and found consistent:
- Author name, affiliation, email and the date "December 2026" are the same in all three papers.
- The titles in the Lee26a/b/c bibitems match the actual titles of the other papers exactly.
- The repository URLs match.
- Lean is v4.36.0 in every paper. The Mathlib tag v4.36.0 is commit fc4f59e5, so the papers agree there too.
- The paper 1 line counts are right: 9,922 lines in the ladder and 17,787 in total.
- All Lean names that paper 1 cites exist at f9723ba.
- The 12 paper 2 declarations and their files exist in `lean_proj`.
- The 57 names in the paper 3 Lean table match the 57 `#print axioms` lines in `VerifyPaper3.lean`, and there are 7 in `VerifyKnifeEdge.lean`.
- Tag `paper3-v0.2` (commit d25fee2) is public.
- The hard-coded numbers in the paper 2 appendix (Theorem 3.6, Theorem 4.2, Corollary 5.1) match the compiled PDF.
- The pdfLaTeX logs have no undefined references.

---

## Series-wide

### S1 — MUST — public tags and commit missing
Several cited references do not exist publicly. `gh api repos/jackylee0503/computable-grain-of-truth/tags` returns `[]`, and the repository has only commits 18e10f0 and f9723ba. So the following do not exist on GitHub, or in any local clone:
- tag `paper1-v1`
- tag `paper2-v1`
- commit `552e813` (GitHub answers "No commit found for SHA: 552e813")
- `VerifyPaper2.lean`

They are cited at:
- Paper 1: l.847–848 (Lee26b, tag paper2-v1)
- Paper 2: l.234, 644–645, 669, 675–680 (tag, commit, VerifyPaper2.lean, CI claim) and l.900 (tag paper1-v1)
- Paper 3: l.1977 (paper1-v1) and l.1983–1984 (paper2-v1)

Paper 2's claims that "every theorem … is formally verified" and "6,232 jobs" cannot be checked by a reader until this code is public.

**Fix:** push the 16 Paper 2 modules and `VerifyPaper2.lean`. Create `paper1-v1` at f9723ba and `paper2-v1` at the new commit. Re-run the clean-clone build and update "6,232 jobs" and "552e813" if they change. Confirm that CI passes at the tag. No text change is needed if the tags end up as cited.

### S2 — MUST — stale arXiv source for paper 3
`paper3/paper3_arxiv.tex` and its PDF date from commit 054bb22, 11:49. They lack all of today's changes (`diff` gives 163 lines):
- the series paragraph
- the Lee26a/Lee26b bibitems
- every citation-audit fix (Hut03 Thm. 1(i), LTF16 Def. 2, WHLT25 §8 wording, Nac97 §1.3, MNW25 hedge)

The commit message says this file is the arXiv source.

**Fix:** delete `paper3_arxiv.tex` and its PDF, or regenerate them from `paper3_v0_2.tex`. Upload only the current file.

### S3 — SHOULD — "Use of AI and the author's role" disagrees on which models were used
- P1 l.105–106: "produced by commercial large-language-model agents" (no models named).
- P2 l.110–113: "OpenAI GPT models through the Codex CLI, Anthropic Claude models through Claude Code, and Google Gemini models".
- P3 l.128–130 and l.1794–1796: "OpenAI GPT-6.2 through the Codex CLI and Anthropic Claude Opus through Claude Code. Drafting, statement audits and adversarial reviews used Claude Opus and Claude Fable" (no Gemini).

`SERIES_FINAL_VERIFICATION.md` (V8) requires the same text in all three papers. In substance they now disagree on whether Gemini was used.

**Fix:** use one paragraph in all three papers, and in paper 3's appendix l.1794–1796. The author must confirm the bracketed part:
```
The Lean proofs, the decomposition of the targets into lemmas, the paper-proof sketches
and the text of this paper were produced by large-language-model agents: OpenAI GPT
models (GPT-6.2) through the Codex CLI and Anthropic Claude models (Claude Opus, Claude
Fable) through Claude Code[, and Google Gemini models]. Every review, audit or
``adversarial review'' mentioned in this paper was a run of one of these models, not a
human referee.
```

### S4 — NIT — version strings differ
The versions are the same but written differently:
- P1 l.592–593: "Lean~4 (v4.36.0) … Mathlib (v4.36.0)"
- P2 l.638–639: "\lean{leanprover/lean4:v4.36.0} … Mathlib (\lean{v4.36.0})"
- P3 l.308: "Lean \lean{v4.36.0} and Mathlib \lean{fc4f59e5}"
- P3 l.1501: "Lean~4.36.0 … at commit \lean{fc4f59e5}"

**Fix:** everywhere, write `Lean~4 (v4.36.0) with Mathlib v4.36.0 (commit \lean{fc4f59e5})`.

### S5 — NIT — section-title case
Papers 1 and 2 use Title Case for numbered sections ("Preliminaries and Model", "Related Work"). Paper 3 uses sentence case ("Forced exact mixing", "Lean verification"). Pick one style for the series. amsart normally takes either, but a series should match.

### S6 — NIT — MSC codes
Paper 3 (l.70) has no 68V20, although it has a Lean development. Papers 1 and 2 list 68V20.
**Fix (P3 l.70):** `\subjclass[2020]{Primary 91A20, 91A26; Secondary 68T05, 03D80, 68V20}`

### S7 — NIT — bibliography style
- Within one bibliography, some entries say "LNCS 9394" and "LNCS 12699" while others say "Lecture Notes in Comput.\ Sci.\ 7070" (P1 l.821, 841, 909; P2 l.878, 893, 956).
- WH25 has no volume (P1 l.915, P2 l.961). The audit gives LNCS 16058.

**Fix:** use one form throughout, for example `Lecture Notes in Comput.\ Sci.\ 16058` for WH25.

### S8 — NIT — Lee26a bibitem
P2 l.900–901 gives the tag and the commit. P3 l.1975–1977 gives only the tag. Add `, commit \lean{f9723ba}` to P3 l.1977 so the two match.

---

## Paper 1 (`paper1/paper1_preprint.tex`)

### P1-1 — MUST — l.749–750, open problem (3) contradicts Nachbar and Paper 2
Quoted: "(3) Establish a measure-valued analogue with a margin $\varepsilon$ independent of $\delta$ (and possibly independent of the prior)."

The paper now credits Nac97 Prop. 4(2) with exactly this for pure strategies (l.177–179, 209–211, 684–685): one ε for every δ, and in fact for every belief. The companion paper proves it for randomized computable policies:
- for measure priors on positive-security games, with ε independent of δ and P (P2 Thm. 3.6);
- for measure-kernel priors on every game in 𝒢 under self-dominance (P2 Thm. 3.4).

Paper 1 already cites Lee26b. Listing this as open is false.

**Replacement:**
```
\item Measure-valued analogues are proved in the companion paper~\cite{Lee26b}
  (Theorems~3.4 and~3.6 there; for pure strategies see~\cite[Prop.~4(2)]{Nac97}). What
  remains open is a $\delta$-uniform margin for measure priors that cover all computable
  pure opponents but are not self-dominating, on zero-security games in $\GameClass$.
```

### P1-2 — MUST — the novelty claim ignores what Nachbar's Rem. 7 says
No sentence still calls the matching-pennies extension "open". But the text only says Nachbar "discussed patient players" in Rem. 7. Per `paper2/CITATION_AUDIT.md`, Rem. 7 says verbatim: "It is not known to what degree Proposition 5 extends to players who are patient (δ is high), although it **does extend** for some nongeneric stage games, such as Matching Pennies."

Proposition 5 is the randomizing-Turing-machine result. Matching pennies is in 𝒢_{m,n}, and paper 1 claims as new exactly "the δ-uniform margin for randomized computable policies". A referee who opens Rem. 7 will find that paper 1 understates it. Paper 2 (l.725–727) reports Rem. 7 correctly, so the two papers also disagree. Four places need changing.

(a) l.674–677. Quoted: "…for sufficiently small $\delta$~\cite[Prop.~5]{Nac97}, and discussed patient players in nongeneric games such as matching pennies in~\cite[Rem.~7]{Nac97}."
Replace with:
```
for sufficiently small $\delta$~\cite[Prop.~5]{Nac97}, and remarked that the extent to
which this extends to patient players is unknown in general, although it does extend for
some nongeneric stage games such as matching pennies~\cite[Rem.~7]{Nac97}.
```

(b) l.681–685. Quoted: "…and in obtaining a margin uniform in $\delta$ for \emph{randomized} computable policies; for deterministic policies and measure-valued beliefs, $\delta$-uniformity is already present in~\cite[Prop.~4(2)]{Nac97}."
Replace with:
```
and in obtaining a margin uniform in $\delta$ for \emph{randomized} computable policies on
every game of $\GameClass$; for deterministic policies and measure-valued beliefs,
$\delta$-uniformity is already present in~\cite[Prop.~4(2)]{Nac97}, and for randomizing
players in matching pennies Nachbar states in~\cite[Rem.~7]{Nac97} that Proposition~5
extends to patient players.
```

(c) l.209–212, contribution 1. Quoted: "what is new here is the $\delta$-uniform margin for \emph{randomized} computable policies under a fixed semimeasure prior over possibly partial programs."
Replace with:
```
what is new here, as far as we know, is a $\delta$-uniform margin for \emph{randomized}
computable policies on the whole class $\GameClass$, under a fixed semimeasure prior over
possibly partial programs (for matching pennies, Nachbar~\cite[Rem.~7]{Nac97} states
that his result for randomizing players extends to patient players).
```

(d) l.137–139, introduction. Quoted: "for randomizing players he first treated small discount factors~\cite[Prop.~5]{Nac97} and later every fixed discount factor~\cite{Nac05}."
Replace with:
```
for randomizing players he first treated small discount factors~\cite[Prop.~5]{Nac97},
noting that this extends to patient players in some nongeneric games such as matching
pennies~\cite[Rem.~7]{Nac97}, and later every fixed discount factor~\cite{Nac05}.
```
For consistency, also change table row l.180–181 to `& Nachbar~\cite[Prop.~5, Rem.~7]{Nac97} \\`.

Other places checked for an implied δ-novelty claim (no change needed):
- the abstract, l.89–95: it states the result and does not claim the uniformity is new;
- l.153–154;
- l.203;
- l.693;
- l.713–715, which already says "The $\delta$-uniformity itself is not new for pure strategies". Optional: end that sentence with "…the point is that it survives randomization on all of $\GameClass$."

### P1-3 — SHOULD — l.597, the paper does not give its own tag
Papers 2 and 3 cite paper 1's code as tag `paper1-v1`, but paper 1 gives only the commit.
Quoted: "at commit \lean{f9723ba}."
Replacement: `at tag \lean{paper1-v1} (commit \lean{f9723ba}).` This depends on S1.

### P1-4 — SHOULD — l.766, ambiguous reference
"Section~\ref{sec:open}(4)" prints as "Section 7(4)". Section 7 has two numbered lists, the limitations 1–5 and the open problems (1)–(5). Read as open problem (4), it points to the wrong item: that one is "on-path failure", not the 4×2 game.
Replacement: `item~4 of the list of limitations in Section~\ref{sec:open}`.

### P1-5 — NIT — l.317 and l.411–414, unformalized claims not marked
- Remark 2.3 (`rem:utm-ax`) is listed at l.764 as unformalized, but unlike Remark 3.3 it has no "(\emph{Unformalized remark.})" label. Add the label at the start of l.318.
- The claim at l.411–414 that "the supremum over computable policies coincides with the supremum over all policies" (policy-tree approximation) is a mathematical claim. It is not in the Lean table, and the "only unformalized claims" sentence at l.763–767 leaves it out. Add `, the policy-tree remark after Theorem~\ref{thm:main}` to that list, or mark it "(informal)".

### P1-6 — NIT — l.240–243, "Turing oracles" listed as a hypothesis
Quoted: "relaxes the hypotheses of Theorem~\ref{thm:main} one at a time (the universal machine, deterministic opponents, semimeasure beliefs, Turing oracles)". An oracle is not a hypothesis of Theorem 3.1.
Replacement: `relaxes the hypotheses of Theorem~\ref{thm:main} one at a time (the universal machine, deterministic opponents, semimeasure beliefs), extends it to learners with an arbitrary deterministic Turing oracle, and isolates`

### P1-7 — NIT — l.162 vs l.189, LH18 pinpoint
The text says `\cite[Thm.~25 and its proof]{LH18}`, but table l.189 says `\cite[Thm.~25]{LH18}` for the same 1/9 claim. Make the table `\cite[Thm.~25 and its proof]{LH18}`.

### P1-8 — NIT — l.227–228, line count reads as Mathlib's
Quoted: "in Lean~4 (v4.36.0) with Mathlib (approximately 18,000 lines of Lean code, …)". This reads as if Mathlib has 18,000 lines.
Replacement: `in Lean~4 (v4.36.0) with Mathlib; the development has approximately 18,000 lines of Lean code, zero \lean{sorry}, and uses only the standard axioms \lean{propext}, \lean{Classical.choice}, and \lean{Quot.sound}.`

### P1-9 — NIT — l.672–673 vs P2 l.721, Assumption M
P1 says "Assumption~M (satisfied by matching pennies and rock--paper--scissors)". P2 says "(satisfied by matching pennies)". Use the P1 wording in P2.

### P1-10 — NIT — l.89–95, abstract
One sentence of the abstract runs about 75 words. Split it after "rock--paper--scissors": `… rock--paper--scissors. There is a single constant $\varepsilon>0$, depending only on $U$ and $G$, such that for every …`.

### P1-11 — NIT — l.264–268, overfull box
The displayed history is 16 pt overfull (log). Use `\begin{multline*}…\end{multline*}` or shorten it to `h=((a_0,(b_0,r_0)),\dots,(a_{L-1},(b_{L-1},r_{L-1})))`, dropping the `\bigl/\bigr`.

---

## Paper 2 (`paper2/paper2_preprint.tex`)

δ-uniformity and Nachbar: no sentence claims δ-uniformity as new in itself, and no sentence calls the matching-pennies extension "open". l.725–727 reports Rem. 7 correctly. Checked:
- the abstract, l.96–98
- the contribution, l.218–219
- table l.176
- theorem title l.462
- l.732–734

### P2-1 — SHOULD — l.731–736, the comparison with Rem. 7 stops short
The paragraph quotes Rem. 7 ("it does extend for some nongeneric stage games such as matching pennies"). It then claims Theorem 3.6 for randomized policies on positive-security games, which include matching pennies, but never says how the two relate. This is the same issue as P1-2.
Replace l.731–734 ("Theorem~\ref{thm:t2plus} proves … in~\cite[Prop.~4(2)]{Nac97}),") with:
```
games including coordination games. Theorem~\ref{thm:t2plus} proves, for computable
\emph{randomized} policies, a single margin uniform in both the discount factor and the
measure prior on all positive-security games in $\GameClass$. For pure strategies such a
margin is already in~\cite[Prop.~4(2)]{Nac97}, and for randomizing players in matching
pennies Nachbar states in~\cite[Rem.~7]{Nac97} that Proposition~5 extends to patient
players; Theorem~\ref{thm:t2plus} covers every positive-security game in $\GameClass$
with an explicit $(\delta,P)$-uniform margin. Meanwhile
```
Keep l.735–736 ("Theorem~\ref{thm:h4a} shows …") after "Meanwhile".

### P2-2 — SHOULD — l.667–668, caption claim is false
Quoted: "(namespaces match the filenames, e.g., \lean{GrainOfTruth.Games.AdjunctionUTM}, \lean{H5Abstract}, …)".

In `lean_proj`, `H5AbstractImpossibility.lean` declares `namespace H5Abstract`, and `PositiveSecurityMeasureImpossibility.lean` declares `GrainOfTruth.Games.PositiveSecurityMeasure`. The caption's own example contradicts it.
Replacement: `(each file declares its own namespace, e.g., \lean{GrainOfTruth.Games.AdjunctionUTM}, \lean{H5Abstract} in \lean{H5AbstractImpossibility.lean}, \lean{H5Corollaries}, \lean{H5BRClosedIncompatible}).`

### P2-3 — SHOULD — no series statement
Paper 1 says "This is the first of three papers" and paper 3 says "This is the third paper of a series". Paper 2 never says where it sits; it cites Lee26c only inside Remark 5.3.
Insert after l.161 ("…overcomes the obstruction."):
```
This is the second of three papers. The first~\cite{Lee26a} proves the baseline theorem;
the third~\cite{Lee26c} turns to reflective-oracle players, for which a grain of truth is
possible, and asks which exact mixing and exact ties near-optimality forces.
```

### P2-4 — NIT — l.681–683, "macOS" twice
Quoted: "audited on macOS … invoked with \lean{--inadvisably-no-sandbox} under macOS". Delete the second "under macOS".

### P2-5 — NIT — l.359, font warning
`\textbf{H1}` inside a section title gives the font warning "Font shape T1/lmr/bx/sc undefined". Write `(H1, H2, H4)` without `\textbf` in the `\section{}` argument.

### P2-6 — NIT — l.96–98 and l.218–219, "randomized" missing
These two places describe the δ- and P-independent margin without saying "randomized". Optional: "…for computable, possibly randomized, policies…", so that it does not read as competing with Nac97 Prop. 4(2).

---

## Paper 3 (`paper3/paper3_v0_2.tex`)

δ-uniformity and Nachbar: paper 3 makes no claim about δ-uniformity and does not call Nachbar's matching-pennies extension open.

### P3-1 — MUST — abstract too long for arXiv
The LaTeX source of the abstract is 3,608 characters (l.77–121). The arXiv metadata field takes at most 1,920. The PDF abstract is also unusually long for a math paper: an enumerated list of five items plus a paragraph, about 500 words.

**Fix:** prepare a metadata abstract under 1,920 characters, and preferably use it in the PDF as well. Suggested text (about 1,450 characters):
```
Reflective-oracle constructions give a Bayesian player a grain of truth and hence, by
Kalai-Lehrer merging, convergence to epsilon-Nash play. We ask what such play forces. In
repeated matching pennies with normalized discount delta and b = 1 - delta, let pi be
epsilon-optimal under a prior dominating threshold opponents. (i) If pi is globally
epsilon-optimal, every subtree contains, within an explicit depth, a history at which
pi plays 1 with probability exactly t, for every epsilon < t < 1 - epsilon; the same
holds for history-dependent targets. (ii) Against the threshold-1/2 opponent with
dominance constant w and epsilon < b/2, the expected number of non-tie rounds is at most
log(1/w)(b^2 + b^-2)/(b/2 - epsilon)^2, uniformly in the horizon. (iii) At and above
epsilon = b/2 we give a complete truth table: above it non-ties can be unbounded even
under a correct prior; on it the answer depends on w. (iv) We prove energy bounds for
the opponent's mixing and for the realized saddle gap of two mutually dominating
Bayesian players in finite constant-sum games. (v) Taking the Kakutani-Fan-Glicksberg
theorem as an explicit premise, we prove in Lean that on a concrete machine model a step
reflective oracle and an optimal agent exist for which forms of (i) and (ii) hold at
epsilon = 0. Estimability and limit-computability of the oracle are not treated. Every
result is tagged as Lean-verified, Lean-verified with KFG as a hypothesis, or paper-only.
```

### P3-2 — SHOULD — l.67–68, date field
Quoted: `\date{December 2026 (v1; status of every claim in \S\ref{sec:intro} and \S\ref{sec:lean}, open items in \S\ref{sec:status})}`.

The paper calls itself "v1" here, but "v0.2" in the text (l.1505, 1518) and in its tag `paper3-v0.2`. Section pointers do not belong in a date field.
Replacement: `\date{December 2026}`

### P3-3 — SHOULD — references to unpublished drafts "v0.1" and "v0.2"
On arXiv this will be version 1. No reader has seen a "v0.1", and "open problem 2 of v0.1" cannot be looked up. Replacements:
- l.548–549: "In v0.1 this corollary was on paper only." → delete the sentence.
- l.571: "Open problem~2 of v0.1 asked what" → `A natural further question is what`
- l.596–597: "Part (iii) answers open problem~2 of v0.1 as an energy bound." → `Part (iii) answers this question in the form of an energy bound.`
- l.679: "In v0.1 the case $\varepsilon=b/2$ was open. It splits" → `The case $\varepsilon=b/2$ splits`
- l.1504–1505: "Eleven of the 57 are the declarations of v0.1 and forty-six are new in v0.2." → `Eleven of the 57 come from an earlier, unpublished draft of this paper; forty-six were added for the present version.`
- l.1517–1518: "Declarations of v0.1 live in … those of v0.2 mostly live in" → `The eleven earlier declarations live in the namespace \lean{GrainOfTruth.Games}, which we omit; the others mostly live in`
- l.1662: `\subsection{What happened to the open problems of v0.1}` → `\subsection{Questions from an earlier draft}`. Optionally drop the subsection and fold its four items into Section 7.
- l.1832–1833: "covered the eleven declarations of v0.1 and two batches of v0.2" → `covered the eleven earlier declarations and two later batches`

### P3-4 — SHOULD — l.1378 contradicts l.1435 and the citation audit
- l.1378 says: "\cite{Hut03,Gos11,Lei16,Nac97} were read in the original".
- l.1435–1436 pinpoints Nac97 by "numbering of the 1996 working-paper version".
- `paper3/CITATION_AUDIT.md` l.10 says "Nachbar 1997 was read only in its 1996 working-paper version … The journal version could not be opened."
- The bibitem (l.2017–2020) is the Econometrica version.

Replacements:
- l.1378–1379: `\cite{Hut03,Gos11,Lei16} were read in the original; \cite{Nac97} and \cite{San98} in their working-paper versions;`
- l.1435–1436: `In Nachbar's matching-pennies example (Section~1.3 of the 1996 working-paper version of~\cite{Nac97}),`
- Optionally, append to the Nac97 bibitem: `; working-paper version, 1996`.

### P3-5 — SHOULD — l.313–314, logs cited by branch name
Quoted: "\url{https://github.com/jackylee0503/AutoResearchHarness-V2}, branch \lean{phase2-walking-skeleton}". A working branch is not stable: it can be rebased or deleted. Cite an immutable commit or tag instead, for example the commit that contains the final logs (054bb22 or later), or a new tag `paper3-v0.2-logs`.
Replacement: `…AutoResearchHarness-V2}, commit \lean{<sha>} (tag \lean{paper3-logs}), directory \lean{research/got/paper3/}.` Also say clearly at l.316 that commit names such as d427735 belong to a third repository, the private formalization repository, of which `reflective-bayesian-play-lean` is a snapshot. Otherwise a reader cannot find them.

### P3-6 — NIT — l.142, what [L|KFG] claims rest on
Quoted: "The correctness of every claim tagged \stL\ or \stK\ rests on the Lean kernel alone." For [L|KFG] it also rests on KFG being true.
Replacement: `The correctness of every claim tagged \stL\ rests on the Lean kernel alone, and of every claim tagged \stK\ on the Lean kernel together with the classical Kakutani--Fan--Glicksberg theorem.`

### P3-7 — NIT — l.58–61, title
The title has 27 words and is very long for arXiv listings. Optional: shorten it, for example "What Does Reflective Bayesian Play Force? Exact Mixing, Exact Ties, and Mutual Learning". If you change it, update the Lee26c bibitems in P1 l.852–854 and P2 l.905–907 to the identical text.

---

## Counts

| Paper | MUST | SHOULD | NIT |
|---|---|---|---|
| Series-wide | 2 (S1, S2) | 1 (S3) | 5 (S4–S8) |
| Paper 1 | 2 (P1-1, P1-2) | 2 (P1-3, P1-4) | 7 (P1-5 to P1-11) |
| Paper 2 | 0 | 3 (P2-1 to P2-3) | 3 (P2-4 to P2-6) |
| Paper 3 | 1 (P3-1) | 4 (P3-2 to P3-5) | 2 (P3-6, P3-7) |
| **Total** | **5** | **10** | **17** |
