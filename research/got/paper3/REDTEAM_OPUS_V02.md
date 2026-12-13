# Red-team report: `paper3_v0_2.tex` (release draft v0.2, 23 pp.)

Reviewer: adversarial referee (Opus). Date: 2026-12-13.
Sources read: `paper3_v0_2.tex` (all 1627 lines), the Lean statements of every cited declaration in
`lean_proj/Library/GrainOfTruth/Games/*.lean` (I read the `...Statement` definitions themselves, not docstrings),
`VerifyPaper3.lean`, `checks/verify59.log` and `checks/cleanreplay_a459ac4_*.log`, HANDOFF.md, REDTEAM_FABLE_HIGH.md,
PAPER3_V02_NOTES.md, CONTINUATION_ORDER.md, PRIOR_WORK_AUDIT.md, the baseline bibliography, and the local WHLT v1 text
(`research/got/literature/whlt2025_v1/whlt_v1.txt`) for the cited locations.
Scratch Lean checks were run only in the scratchpad (see M-1 below and §1.4).

**Counts: BLOCKER 0 · MAJOR 4 · MINOR 13 · NIT 11.**
No cited Lean theorem is false, and none is misquoted in a way that changes the mathematics. The four MAJOR items
are status over-claims (title, abstract item (v), Theorem 6.15) and the missing citation for the central premise
(KFG). All of them can be fixed in the text. None needs a new proof.

---

## 1. Theorem-by-theorem statement audit (paper vs. Lean)

Logs: `verify59.log` and `cleanreplay_a459ac4_verify.log` both report 59 declarations, each with
`[propext, Classical.choice, Quot.sound]` only. The 7/11/41 split in §9.1 (l.1283–1285) is correct.
Toolchain `v4.36.0` and Mathlib `fc4f59e5…` match `lean-toolchain` and `lake-manifest.json`.

| Paper item (line) | Lean declaration | Verdict |
|---|---|---|
| Lemma 3.1 (325) | `DetCapStatement` | Match. Lean is stated for general finite games with a payoff floor; the paper specializes correctly. N is `detcapDepth 2 w 1 c ε L`, which matches (321). |
| Thm 3.2 (338) | `A1ForceStatement` | Match: 0≤ε<t<1−ε; δ^L ≤ (1−max(t,1−t)−ε)/4 = (min−ε)/4; tie-free dominance on depth ≤ \|s\|+N; conclusion \|h\|<\|s\|+N. |
| Thm 3.3 (365) | `A2TargetStatement` | Match. The reduction to 3.2 with κ=min(t,1−t)−ε (373) checks out: 1−ε−κ = max(t,1−t). |
| Cor 3.4 (379) | `Cor34Statement` | Match. The remark at 388–390 is loose (MINOR-4). |
| Rem 3.5 (392) | `NVA12Statement`, `NVA12DStatement` | Match: weights in (0,1), w<1, non-tie at root, binding at u≠[] in the region, δ>0 in the D version. Calling both instances "degenerate" is a statement about the proofs; it is honest. |
| Thm 4.1 (420) | `A3TieStatement` | Match, including constant b²+b⁻², ε<b/2 with no lower bound on ε, and on-path optimality = `0 < π.historyMass h` (the row actions in h have positive π-probability). |
| (L2)/(L4)/(L3) (434–450) | `A3LocalStatement`, `KLMergeStatement` | Match. (L1) is indeed not a conjunct. `kl_merge` gives the post-Pinsker bound. |
| Cor 4.2 (453) | `PathASStatement` (a) | Match. The opponent is `kernelOfPMF σ`; law = `Kernel.trajMeasure`. |
| Thm 4.4 (480) | `G2Statement` (stopping_energy), `FairStatement` | Match: (i) ≤ log(1/w)/(2b) for every π; (ii) b²+b⁻¹; (iii) 1+b⁻³. The note on older constants (497–498) is correct. |
| Cor 4.5 (504) | `PathASStatement` (b),(c) | Match. |
| Cor 4.6 (513) [P] | — | **Correct** (see §2.2). |
| Rem 4.7 (529) | `NVA3Statement`, `NVA3FStatement` | Match. "Strictly prefers one action" (535–536) is a paper reading of "every on-path 0-optimal ρ has ρ([])(1)≠½". The reading is valid (NIT-8). |
| Thm 5.1 (545) | `A3SharpStatement` | Match. The paper lower bound needs k≥1 (NIT-7). |
| Thm 5.2 (571) | `EQ1Statement` (iii) | Match. The "on paper" non-vacuity sentence (578–579) is **false as stated** (MINOR-2). |
| Prop 5.3 (581) | `EQ1Statement` (i),(ii); `PathAS` (d) | Match. |
| Thm 5.4 (597) | `EQ2Statement` | Match, including "best constant below 1" via ∃h with ν-mass 1 and evidence < 1. |
| Thm 5.5 (614) | `EPlusStatement` | Match (`ntCount` = S_k; log(k+2)). Abstract and table write log k (NIT-1). |
| Table 1 (631) | as cited | All cells are correct. The two [P] steps are valid (§2.1). |
| Prop 6.2 (706) | `OLInstStatement` | Match. |
| Thm 6.3 (714) | `OLCondStatement` | Match. **The comment "0<δ is needed" (727–728) is false** (MINOR-1; checked in Lean). |
| Def 6.5 KFG (743) | `SemanticBridge.KFG`, `LiteralS2A.LiteralOracle.KFG` | Match. This is a true theorem (Fan–Glicksberg). The two copies are definitionally equal; I checked `Iff.rfl` in the scratchpad. **No bibliography entry** (MAJOR-4). |
| Thm 6.6 (755) | `S1KFGStatement` | Match (real δ). |
| Def 6.7 (788) | `IsReflective`, `IsStepReflective` | Match. This is WHLT's "step reflective" (WHLT §4, around l.507–517 of the local text; their Def. 7). |
| Prop 6.8 (798) | `S2A/S2B/S2C/S2EStatement` | Match, including uniqueness of the crossing point, λ̄=λ under a.s. halting, and the bisection sampler with outProb summing to 1. |
| Thm 6.10 (842) | `S2FStatement` | Match. Rational δ, every step-RO, every crossing function `cr`. |
| Thm 6.11 (854) | `literal_bridge` / `LitBridge`, `literal_headlines` | Match. (II) is a separate existential, worded correctly. Depth is absent and w is non-explicit, both stated in Rem 6.13(6). |
| Thm 6.12 (881) | `S2ZetaStatement` | Match: (i) a.s. halting only on positive-evidence h; (ii) equal evidence; (iii) dominance; (iv) optimal agent. |
| Thm 6.14 (964) | `TSampStatement`, `TSampEpsStatement` | Match. This is a merge of two declarations on two **different** `SamplerAlgebra` copies. The hit part (ε≥0, "consistent with the hard-coded target opponent") comes from Eps; the set equality (ε=0) comes from `SamplerTarget`. |
| Thm 6.15 (985) | `sampler_literal_teps` | **Stronger than Lean** (MAJOR-3). The Lean statement has the hit clause only, not the set equality. |
| Prop 6.17 (1023) | `BAStatement`, `BLStatement` | (b) matches. In (a) "halts **surely** … outputs 0 surely" is stronger than Lean, which has `outProb = 1`, i.e. probability 1 (MINOR-3). |
| Thm 7.1 (1118) | `GenMutualBinvStatement`, `Mutual2BinvStatement` | Match: rational payoffs in [0,1], security certificates at a common v, coordinate transport via `fromP2Gen`, constant 2(b²+b⁻¹). |
| Cor 7.2 (1138) | `FGCorStatement` (b)–(d) | Match: old constant b⁻²; a.s. for MP only. |
| Thm 7.3 (1150) | `LowerStatement`, `LowerPinnedStatement` | Match, including the pinned gap and the evidence at depth N. The arithmetic in 1162–1167 is correct. |

### 1.1 KFG premise visibility
Every [L|KFG] item states "Assume KFG" in the theorem body (Thm 6.6, 6.11, 6.15, Prop 6.8(a,b), 6.17). Table 3
has a premise column, and Fig. 1 marks KFG. Thms 6.10 and 6.12 correctly carry no premise, because they take O as
input. **Pass**, except in the title (MAJOR-1) and in abstract item (v), where the premise is named but what follows
from it is over-stated (MAJOR-2).

### 1.2 Status discipline: S2 and B1
- S2 as ordered: the abstract (111–115), intro (225–231), Rem 6.13, O1 (1451–1459) and §10.1 all say that the
  single-component part is proved and that estimability and App. D are untreated. **Pass.** One inconsistency:
  the abstract says "remains open **in part**" (115), while the intro says "the target as a whole is open" (231).
  Use the intro wording in both places.
- B1: O3 and §10.3 call it open and say the generic-O route is ruled out, with the extension to every
  step RO marked as paper-level. **Pass** (see §2.3).
- Over-claims: the title (MAJOR-1), abstract (v) (MAJOR-2) and Thm 6.15 (MAJOR-3). No over-claim in the
  conclusion/§10.

### 1.3 Statement audit of the three late declarations (answers NOTES uncertainty 3)
I compared `literal_headlines`, `single_component_zeta` and `sampler_literal_teps` with the paper.
- The first two match Thm 6.11(II) and Thm 6.12 exactly.
- The third matches the hit clause but not the set-equality clause that Thm 6.15 implicitly imports (MAJOR-3).
- §9.3 (1392–1394) can now cite this comparison.

### 1.4 Scratch Lean check (MINOR-1)
`/private/tmp/claude-501/s/561686680862/scratchpad/OlcondZero.lean` restates `OLCondStatement` with `0 ≤ δ` in place
of `0 < δ`. It reuses the original proof with `hδ0.le` replaced by `hδ0`, and it compiles with the three standard
axioms. The original proof uses `hδ0` only through `.le`.

---

## 2. Paper-only proofs

### 2.1 Table 1: the [P] cells
- **Bottom-right cell** (ε>b/2, 0<w<1). Correct. The E2 witness satisfies
  NV(ρ) ≤ NV(π)+b/2 ≤ NV(π)+ε at every positive-evidence history. Dominance with constant w and the best
  constant <1 carry over from Thm 5.4(a). sup S_k=∞ follows from 5.4(d). The witness is C_{1/2} and globally
  optimal, so it satisfies the hypotheses of Thm 4.1 except ε<b/2. Remark: this could be a two-line Lean corollary
  of `forced_endpoint` if you want the cell to be [L].
- **Top-left cell** (ε<b/2, w=1). S_k ≤ 0·(…) and S_k ≥ 0, so S_k = 0. Correct. Since 1/1 = 1 in `w.toReal`,
  log 1 = 0.
- The paragraph at 663–671 is correct. b/2 is the exact threshold for a uniform bound at w<1. At w=1 the
  threshold is also b/2, but the boundary falls on the bounded side (Thm 5.2). You might say so explicitly.

### 2.2 Cor 4.6 (b²+b⁻¹)
**Correct.**
- `ThresholdHalf` together with "ν is a measure kernel" gives z(h)=½ at every non-tie h. This is `fg_corollaries`
  (a), and it holds pointwise, not only on-path.
- So [b·z − ε]₊² = (b/2−ε)² whenever b/2−ε>0, and NT=0 otherwise.
- Summing along play and applying Thm 4.4(ii) gives the bound.
- No hidden hypothesis: ε may be negative. If it is, on-path optimality fails at the root under dominance, so the
  statement is vacuous.

### 2.3 §10.3: extension to every step RO and the rigidity argument
The argument is **sound** and correctly tagged [P]. I checked the proof facts it uses:
- `LiteralS2F.agent_code d` (l.410) builds A as "query (d, x, ½), then output the answer bit".
- `d` comes from `decider_code δ.num.toNat δ.den`.
- Hence A and D are **independent of O**, and π_A(1|h)=O(D,enc h,½).
- The threshold codes used by `literal_headlines` are of the "query A at threshold t, output the complement"
  type. They halt surely under every step RO.
- `oracle_conditional` needs only optimality under ζ^O (S2F, ∀O) and dominance by one mixture term.
- So the forced hit at every rational t∈(0,1) holds for every step RO with 0<δ<1. By MINOR-1 it also holds at
  δ=0.
- Interior answer ⇒ crossing point exactly ½. Pointwise convergence then keeps O_n(D,x,½) ∈ (0,1) eventually,
  so the crossing stays exactly ½.
- The paper correctly limits the claim to the interior case. (Fable noted that the boundary case {0,1} allows
  one-sided moves.)

Fix (MINOR-11): state explicitly the two proof facts the extension uses:
- A, D and M_{s,t} do not depend on O.
- π_A(1|h)=O(D,enc h,½).

The line about D at 1502–1505 ("has a query node about every pinned machine on some branch … small index") is also
a fact about the construction that is not in any statement. Label it so.

Cheaper alternative: a ∀O version of `literal_headlines` is a short Lean composition, and it would turn the [P]
into [L|KFG].

### 2.4 Other paper-level sentences checked
- **Thm 5.1 construction (554–566).** Correct. Shortfall ½+η at tilted depths; discounted gap
  ≤ b(½+η)/(1−δ^M) ≤ ε. At δ=0 we have b=1 and need ½+η ≤ ε, which is possible. S_k ≥ ⌊(k−1)/M⌋+1 only for k≥1
  (NIT-7).
- **Remark 4.3.** Correct. Non-tie cost ≥ b/2: the true value of π is ≤ ½ by (L1), and the deviation "match now,
  then uniform" earns b+δ/2.
- **Remark 7.4(2).** Correct. [b g]² ≥ (bη)²·1[g>η] pointwise at ε=0. (This is a pointwise bound, not
  Markov's inequality as such. The name is harmless.)
- **Thm 7.3 discussion (1162–1167).** Correct. Best constants w₁* ≤ 2·4⁻ᴺ and w₂* ≤ 4⁻ᴺ+(¾)ᴺ, so log(1/(w₁*w₂*))
  = Θ(N).
- **"Uniform strategy cannot serve as π" (772–773).** True, but not proved or tagged (MINOR-12). Sketch: the
  semantics contains thr([],1/3), which is "always column 0" after [] when π≡½. Along the all-0 column history its
  evidence weight is ≥ wt>0, while any kernel that keeps predicting 1 with probability ≥½ decays like 2⁻ⁿ. So the
  predictive eventually favours 0, and a greedy deviation beats ½.
- **Thm 5.2 non-vacuity remark (578–579): FALSE as stated.** See MINOR-2.

---

## 3. Findings by severity

### MAJOR

**MAJOR-1. The title over-claims (l.59–62).**
"…with a Lean-Verified Oracle Bridge". What is Lean-verified is:
- a KFG-conditional bridge,
- for a mixture-prior variant on the paper's own machine model,
- with a non-effective oracle and rational δ.

The paper says elsewhere (225–231, O1) that the targeted bridge is open. A reader of the title alone will believe
the WHLT bridge has been formalized.
Fix: "…and a KFG-Conditional Lean Formalization of an Oracle Bridge", or drop the clause from the title.

**MAJOR-2. Abstract item (v), l.105–110: "and that (i) and (ii) hold at ε=0 for that agent against threshold
machine codes."**
Item (i) in the abstract includes:
- an explicit depth,
- history-dependent targets,
- every subtree, and
- the no-finite-grid statement.

Item (ii) includes "almost surely only finitely many rounds are non-ties".

What `literal_headlines` actually states:
- (a) is an exact hit at constant rational t∈(0,1), with **no depth**.
- (b) is the count bound with a **non-explicit** w (Rem 6.13(6)).
- Both hold only for **0<δ<1**.
- There is no a.s. statement for the literal agent, and no no-finite-grid declaration for it. The no-finite-grid
  consequence is a paper one-liner.
- The moving target holds only at the sampler level, with a contentless depth (Rem 6.16(1)).

Fix: "…and that the exact-hit part of (i) at every rational level (without explicit depth) and the count bound of
(ii) hold at ε=0 for that agent, for rational 0<δ<1."

**MAJOR-3. Theorem 6.15 (l.985–993) is tagged [L|KFG] but is stronger than `sampler_literal_teps`.**
- The theorem says "the conclusion of Theorem 6.14 holds for π_A". Theorem 6.14's conclusion includes the ε=0 set
  equality {p(h)}∩(0,1) = SO(S).
- `sampler_literal_teps` contains only the hit clause.
- The set-equality declaration `sampler_moving_target` is on the `SamplerTarget.SameO.SamplerAlgebra` type. The
  literal witness is on `SamplerLiteral`/`SamplerTargetEps` copies, and no transport to `SamplerTarget` is declared.
  Rem 6.16(6) itself says the copies are distinct types.
- The set equality for the literal agent is true mathematically, by transport, but it is not a Lean statement.

Fix (either):
- (i) "…the first conclusion of Theorem 6.14 (exact hit) holds…", and add "the set equality for π_A is a paper
  corollary (transport between interface copies) [P]"; or
- (ii) add a 10-line transport declaration.

**MAJOR-4. The central premise KFG has no citation (l.150–152, 743–753, 1460–1461).**
The paper calls KFG "a true textbook theorem" and builds the whole oracle layer on it, but cites no source. A
referee must be able to check that the Lean `KFG` (Def 6.5) is a known theorem.
Add:
- S. Kakutani, *A generalization of Brouwer's fixed point theorem*, Duke Math. J. 8 (1941) 457–459;
- K. Fan, *Fixed-point and minimax theorems in locally convex topological linear spaces*, Proc. Natl. Acad. Sci.
  USA 38 (1952) 121–126;
- I. L. Glicksberg, *A further generalization of the Kakutani fixed point theorem, with application to Nash
  equilibrium points*, Proc. Amer. Math. Soc. 3 (1952) 170–174;
- and a textbook form matching the closed-graph statement: C. D. Aliprantis and K. C. Border, *Infinite
  Dimensional Analysis*, 3rd ed., Springer 2006, the Kakutani–Fan–Glicksberg corollary in Ch. 17 (Cor. 17.55 in my
  copy; please confirm the number).

Then add one sentence: closed graph in E×E with values in compact K implies closed-valued upper hemicontinuity,
which is the textbook hypothesis.

The rule "no new references" (NOTES §1, last row) cannot apply to a premise of this weight.

### MINOR

**MINOR-1. "The hypothesis 0<δ is needed; there is no headline at δ=0" (727–728) is false as mathematics.**
- `oracle_conditional` uses `hδ0` only as `hδ0.le`. My scratch restatement with `0 ≤ δ` compiles with standard
  axioms (§1.4).
- So Thm 6.3, and hence Thm 6.11(II), also hold at δ=0. Rem 6.13(9) (942) and Fig. 1 (1076–1077) describe only the
  Lean status.
- Fix: "The Lean statement assumes 0<δ; the proof uses only 0≤δ." Better, re-state the declaration with 0≤δ and
  remove the δ=0 caveat.

**MINOR-2. Non-vacuity of Thm 5.2 (578–579): "the hypotheses hold for the point prior on any measure kernel ν with
π≡½" is false.**
- Counterexample: ν ≡ column 0 (deterministic), π ≡ ½, δ=½. Under the point prior, the deviation "always 0" has
  normalized value 1, while π has ½. The gap is ½ > b/2 = ¼, so π is not on-path b/2-optimal.
- Correct witness: ν = the fair coin at every history. Then every policy has value ½, and ν is trivially C_{1/2}
  for π≡½.
- A Lean instance is a few lines and would remove caveat C1's second sentence and part of O6.

**MINOR-3. Prop 6.17(a) (1028–1029) and the text at 1037: "halts surely … outputs 0 surely".**
Lean has `outProb O₀ M x false = 1`, i.e. probability 1. Write "halts with probability 1 and outputs 0 with
probability 1". (If the proof's M halts surely, say so as a proof fact.)

**MINOR-4. Cor 3.4 remark (388–390).**
"For an abstract prior we have no Lean witness that its hypotheses hold at all rational levels at once. The literal
instance of Theorem 6.11(a) supplies one."
Thm 6.11(a) states the **conclusion** (an exact hit at every rational t in every valid subtree), not the
hypotheses of Cor 3.4. Rephrase: "For the literal agent the conclusion of Corollary 3.4 at ε=0 follows directly
from Theorem 6.11(a) (paper one-liner)."

**MINOR-5. "The path measure of Section 4 agrees with it" (264–265).**
The equality between `pathSum` and expectation under `pathMeasure` is not a declared statement. Mark it as a proof
fact of `path_measure_corollaries`, or as [P].

**MINOR-6. Clean replay (1287–1292): "fresh clone, full rebuild of every imported library module".**
HANDOFF l.106 says the Mathlib packages were reused via `cp -c`, and the a459ac4 replay took 96 s. The project
modules were rebuilt; Mathlib was not. State this.

**MINOR-7. §9.3 (1392–1394): "no record of a separate statement audit".**
Update this with §1.3 of this report, or commission a dedicated audit. As written, it advertises a gap that is now
partly closed, and it is the only place where Thm 6.15's discrepancy would have been caught.

**MINOR-8. Internal process jargon in a paper.**
Examples:
- "A weaker theorem never closes a stronger target" (156);
- §9.3 harness/gate/locked/re-locked/pre-flight/"harness revision… differed in research documents" (1368–1386);
- "Release gates" (1445–1446);
- "the experiment contract for this branch" (1529–1534);
- "frozen baseline", "knife-edge draft" (1284, 1536–1539).

Fix:
- Keep a short, reader-oriented provenance paragraph: automated proof search; independent statement comparison;
  axiom report; non-vacuity theorems; deviations.
- Delete the contract paragraph.
- Move the seven knife-edge declarations out of `VerifyPaper3.lean`, or say once that they are unrelated.

**MINOR-9. Missing standard references (beyond KFG).**
- Ionescu-Tulcea / a probability text (e.g. Kallenberg, *Foundations of Modern Probability*) for the path measure.
- Pinsker's inequality (Pinsker 1964, or Csiszár–Körner).
- Lean 4: de Moura and Ullrich, CADE 2021.
- Mathlib's computability library used for the machine model: Carneiro, *Formalizing computability theory via
  partial recursive functions*, ITP 2019.
- Leike–Hutter 2014/15 ([LH14] in WHLT) for the existence of optimal policies.
- On merging and its rates, relevant to Thms 4.4 and 7.1:
  - Kalai and Lehrer, *Weak and strong merging of opinions*, J. Math. Econ. 23 (1994);
  - Sandroni, *Necessary and sufficient conditions for convergence to Nash equilibrium: the almost absolute
    continuity hypothesis*, GEB 22 (1998), which PRIOR_WORK_AUDIT §3 already flags as unchecked.
- Optional: Harsanyi 1973 (purification), since the "indifference as obstacle" paragraph is about it.

**MINOR-10. The contribution is buried under status apparatus.**
The intro has tags, five result bullets, a novelty paragraph and a three-item "what it does not show" list, all
before §2. A referee will ask for one paragraph that names the 3–4 contributions in order of weight:
1. forced exact mixing: exact value, every subtree, explicit depth, a statement about the optimal policy;
2. the ε=b/2 truth table and the explicit occupation bound;
3. energy bounds for fair response and mutual learning (standard technique);
4. a Lean development, with the KFG-conditional machine-level instance as the evidence that the hypotheses of (1)
   are satisfiable non-degenerately.

Today, non-degenerate non-vacuity of Thm 3.2 rests only on the KFG-conditional literal instance (Rem 3.5, O6).
Say this in the contribution paragraph, because it is the main reason the oracle layer is in the paper.

**MINOR-11. §10.3 rests on unstated proof facts** (see §2.3):
- A, D and M_{s,t} are independent of O;
- π_A(1|h)=O(D,enc h,½);
- D queries every pinned machine on some branch.

State them as facts about the construction, or prove the ∀O variant of `literal_headlines` in Lean.

**MINOR-12. "The bridge is not trivially inhabited: the uniform strategy cannot serve as π" (772–773).**
This is an untagged paper claim. It is true (sketch in §2.4). Tag it [P] and give one sentence of proof, or drop it.

**MINOR-13. The prior-work audit does not cover the v0.2 results (1194–1195, O10).**
The paper discloses this. For an arXiv preprint that is acceptable. Before journal submission, Thms 4.4, 5.2–5.5
and 7.1 should be checked against rates-of-merging and regret-under-dominance results (Hutter's loss bounds;
Kalai–Lehrer 1994; Sandroni 1998; the Ryabko–Hutter line). Also, the full texts of Nachbar 1997 and Jordan 1993
are still unread (PRIOR_WORK_AUDIT l.178).

### NIT

1. Rate: S_k ≥ c·k/log(k+2) in Lean (618). The abstract (99), intro (185) and Table 1 (648) say c·k/log k. This is
   equivalent for k≥2 after changing c. Say "for some (other) c", or write log(k+2).
2. Abstract (97–99) and intro (184–185) read as if a single witness has non-ties at infinitely many depths **and**
   the rate. These are two separate existentials (622). The E+ witness alone does imply S_k→∞, so the sentence is
   defensible, but say "witnesses".
3. "in every subtree **above** a valid prefix" (86): use "below" or "rooted at".
4. Notation clashes:
   - b = 1−δ vs the output bit in λ^O_T(b|x) (784);
   - t as threshold vs round index in E Σ_{t<k} (179, 486ff, 1126);
   - c as cap (318), rate constant (618), crossing point (792) and column action (244);
   - N as depth function (321) vs integer parameters (606, 1152).
5. Rem 6.13(1) (913–914): "Completion does not commute with mixing [WHLT fn. 9]". WHLT fn. 9 says the iterative
   completion "may not preserve the ratios of conditionals". Write "need not commute".
6. Bibliography:
   - `Hut05` merges a book and an IEEE paper into one entry; split them.
   - `Nor22` lacks volume and pages.
   - Prop 6.17's App. C attribution (1046, 1264–1265) is supported by WHLT's main text (§4, completion paragraph:
     "can be completed arbitrarily with appropriate choice of r_O as mentioned in Appendix C"). Cite that location
     as well.
7. Thm 5.1 sketch (563): S_k ≥ ⌊(k−1)/M⌋+1 holds for k≥1.
8. Rem 4.7 (535–536): "strictly prefers one action at the root" is a paper reading of the Lean conjunct
   ρ([])(1)≠½ for every on-path optimal ρ. The reading is valid, but say so.
9. "exact indifference is not merely possible but forced" (1229–1231): add "under the dominance hypotheses of
   Theorems 3.2/4.1".
10. The proof sketch of Thm 6.6 (765) says "a **uniform** positive evidence floor". The floor depends on the
    history; "uniform" means independent of the kernel coordinates. Say that.
11. PAPER3_V02_NOTES.md is stale.
    - Uncertainty 4 says there was no replay at a459ac4; the logs exist and the paper already reports it
      (1290–1292).
    - The order asks about "8 uncertainties", but §3 of the notes lists 13.

---

## 4. Verdicts on the author's self-declared uncertainties (PAPER3_V02_NOTES.md §3)

The notes list 13 items, not 8. Items 1–8 are the substantive ones. All 13 are answered.

| # | Uncertainty | Verdict |
|---|---|---|
| 1 | S2ZETA: are (a) composition with KFG existence, (b) headlines/T for the single-component prior, (c) identification Q = WHLT machine really absent? | **Confirmed absent.** `zeta1`/`LiteralS2Zeta` is referenced only by its own module and by `VerifyPaper3.lean`. No declaration composes it with S2A/S2B or restates `literal_headlines`/T for `zeta1`. Note also that the statement does not say A is the S2F agent; the proof invokes `optimal_agent`. The paper text (899–906) is accurate. |
| 2 | No reference for KFG | **Must fix** → MAJOR-4, with citations given there. |
| 3 | No statement audit of the three late declarations | **Confirmed: no audit file** (CONTINUATION_LEDGER and the AUDIT* files predate them). This report's §1.3 is a statement comparison: two match, and one (`sampler_literal_teps`) is over-quoted by Thm 6.15 (MAJOR-3). Update §9.3. |
| 4 | No clean replay at a459ac4 | **Stale.** `cleanreplay_a459ac4_{build,verify,time}.log` exist: 6431 jobs, 59 declarations, standard axioms, 96 s. The paper already says so. Add the Mathlib-reuse disclosure (MINOR-6). |
| 5 | Table 1 bottom-right [P] monotonicity | **Correct** (§2.1). It could be made [L] with a short corollary of `forced_endpoint`. |
| 6 | §10.3 "for every step RO" | **Sound, correctly [P].** Verified that `agent_code d` / `decider_code` are O-independent (§2.3). State the proof facts (MINOR-11), or add a ∀O Lean composition. |
| 7 | S2F agent = one query (D, enc h, ½) | **Verified** in `LiteralS2F.lean` l.408–415 and l.1632–1634: node [] = query (d,x,½), then output the answer bit; d depends only on δ. The paper correctly calls it a proof fact (850–852). |
| 8 | Cautious related work for the new results | **Adequate for a preprint; insufficient for a journal** (MINOR-13). |
| 9 | App. C attribution for free crossing points | **Supported** by WHLT v1 main text (completion paragraph in §4, local l.522–526), which refers to App. C. Cite both (NIT-6). |
| 10 | Order items not in the paper | Fine to omit Paper-4 reuse (internal). L² triangle, cross-coverage and the audit extension are listed in O9/O10. The notes' claim that all are "listed as open in §10" is not quite right for Paper-4 reuse. Harmless. |
| 11 | Line counts dropped | Fine. |
| 12 | Seven knife-edge declarations | Better to remove them from `VerifyPaper3.lean` or verify them separately (MINOR-8). |
| 13 | Author block copied | Not checked; author's responsibility. |

---

## 5. Citations check
- All 15 cited keys are in the baseline bibliography. No citation appears that is absent from the baseline or from
  PRIOR_WORK_AUDIT.md. Kus26 and MNWH25 are in the audit's table.
- Spot-checks against the local WHLT v1 text all match:
  - Thm 18 (l.768);
  - Def 17 with the Bellman remark (l.756–760);
  - Thm 20 (l.1049);
  - fn. 9 (l.1007–1009);
  - "step reflective oracles" naming (l.516–517);
  - App. C completion freedom (l.524–526).
- Missing: KFG (MAJOR-4) and the standard references in MINOR-9.

---

## 6. Referee-level assessment

**Correctness.** High. Every [L] item matches its declaration, apart from the three wording over-reaches above, and
the axiom footprint is clean. Two paper-level side remarks are wrong: MINOR-1 is a conservative error (understates
the result), and MINOR-2 is a false non-vacuity remark. Neither affects a theorem.

**Novelty.** Thm 3.2/3.3 (forced exact values with explicit depth) is the real contribution and is argued well
against WHLT §8, Nachbar and FY01. The ε=b/2 truth table is new but elementary. The energy bounds are standard
technique, and the authors say so honestly.

**Clarity.** The status discipline is exemplary, but it overwhelms the exposition. The paper reads partly as a claim
ledger: tags everywhere, nine-item and six-item limitation remarks, process history in §9.3. Notation is overloaded
(NIT-4). The oracle layer (§6, about 7 pages) is twice as long as the main result (§3, about 2 pages).

**Submission readiness.** Ready as an arXiv preprint after the text fixes below. For a journal (e.g. GEB, Math. OR,
JAIR, or ITP/CPP for the formal side), the paper should be restructured: contributions up front, §6 condensed, §9
shortened, process detail moved to an artifact appendix, and the prior-work audit extended.

### (a) Verdict
**Ready after minor fixes** (as a preprint). All four MAJOR items are wording or citation fixes and need no new
proof. Optional short Lean compositions would upgrade three [P] steps (MINOR-1, MINOR-11, MAJOR-3). Not yet
journal-ready (MINOR-10, MINOR-13).

### (b) Prioritized fix list
1. **MAJOR-2**: rewrite abstract item (v), keeping only what `literal_headlines` states: exact hit without depth,
   count bound, rational 0<δ<1. Drop the a.s. part, depth, moving target and no-finite-grid claims for the literal
   agent.
2. **MAJOR-3**: restrict Thm 6.15 to the hit clause, and mark the set equality for π_A as [P] (or add a transport
   declaration).
3. **MAJOR-1**: retitle without "Lean-Verified Oracle Bridge", or add "KFG-Conditional".
4. **MAJOR-4**: add Kakutani 1941, Fan 1952, Glicksberg 1952 and Aliprantis–Border to the bibliography, cite them at
   l.151 and l.744, and add one sentence on closed graph ⇔ uhc.
5. **MINOR-2**: correct the E1 non-vacuity remark (fair-coin ν). Optionally add a Lean instance.
6. **MINOR-1**: delete "0<δ is needed". Optionally re-state `oracle_conditional` and `literal_headlines` with 0≤δ,
   then remove Rem 6.13(9) and the Fig. 1 restriction.
7. **MINOR-3, -4, -5, -12**: align four sentences with what Lean states ("probability 1"; Cor 3.4 literal remark;
   pathSum/path-measure agreement; uniform-strategy claim).
8. **MINOR-6, -7**: disclose the Mathlib reuse in the clean replay, and update the §9.3 audit sentence.
9. **MINOR-11**: state the O-independence proof facts behind §10.3.
10. **MINOR-8, -10**: remove process jargon and the contract paragraph; add a four-item contributions paragraph.
11. **MINOR-9, -13**: add the standard references. Before any journal submission, extend the prior-work audit to
    v0.2 results and read Nachbar 1997 and Jordan 1993 in full.
12. NITs 1–11.
