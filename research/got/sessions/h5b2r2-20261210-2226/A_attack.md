<!-- A_attack · claude_code · 2026-12-10 22:40 -->

I've finished checking the analysis against the criteria, the Lean definitions and the Wyeth source; here is the referee report.

# Referee report: round-2 analysis (R1 refutation and R2 audit)

## Verdict: REPAIRABLE

The refutation is correct for the claim round 1 actually made: one oracle O, every real δ, and every `RewardableZeroCounterGame`. In the game G_□, no policy can be optimal at two different discounts. So a fixed O covers at most countably many δ, because Π_O is countable. I could not break any step of this.

The headline goes too far in one place. "R1 REFUTED, therefore H5 is PARTIAL" relies on reading B2 as "for every game". The fixed decisions only say "for every δ". The construction depends on features of G_□ that a game like `rpsGame` does not have. The R2 items hold, with minor notes.

## Objections

**1. MAJOR: the refutation depends on which games B2 quantifies over.**
- **Where:** §1 "Exact theorem" and §3 "Consequence".
- **Source:** [verified: `H5_COMPLETION_CRITERIA.md` l.12] says "∃ O ∀ δ ∈ [0,1) … O, 𝒞_O, ξ^O, Π_O 한 벌". It is silent on G. [verified: `BATCH5_H5_PAPER_PROOF.md` l.27] `BRClosed(Π,P,G,δ)` takes G as an argument, and the P2 non-vacuity check (l.77) uses `rpsGame`.
- **What G_□ supplies:** [inference] The separation argument uses two things only G_□ has:
  - an all-zero column, so `stageCap = 0`;
  - a column that pays every row the same, so rewards do not depend on the learner's later actions.
- **Why that matters:** [inference] The lower bound "forcing the better row earns at least β·B_better" holds only because rewards are non-negative and the baseline is zero. Then the posterior weight β of μ costs nothing.
- **How it breaks in RPS:**
  - **Baseline:** [verified: `lean_FiniteGames.lean` l.185–190] the opponent can only hold the learner down to 1/2, via the uniform mixed column. [inference] So every return carries a baseline of about 1/(2(1−d)). The bound becomes "β·(baseline + B_better)", which does not beat "baseline + B_worse + error".
  - **Off-path beliefs:** [inference] If π is pure on the worse row at h_t, the better-row branch has zero π-mass. Merging gives no control there, so the remaining (1−β) of the posterior can predict anything on that branch.
- **Repair:**
  - (a) The user should fix the quantifier over games:
    - "∃O ∀δ ∀G", which is what round 1 claimed, is refuted by this analysis;
    - "∃O ∃G ∀δ", or a fixed G such as `rpsGame`, is **open**. The verdict table should say "REFUTED (∀G reading)", not plain "REFUTED".
  - (b) The current proof does extend to any admissible game that has an all-zero column and a column paying all rows the same positive amount. For other games, a new separation argument is needed, for example one that uses mixed support at h_t to make both branches on-path.

**2. MINOR: the "exact characterization" (BRClosed holds exactly at the O-estimable discounts) is only sketched, and the refutation does not need it.**
- **Where:** §1, "necessity", which goes from "π is optimal at d" to "d is O-estimable".
- **What the refutation needs:** [inference] Only the separation lemma plus countability of Π_O.
- **What the sketch leaves out:** [inference] The necessity direction also needs:
  - one fixed definition of "O-estimable". [verified: `wyeth2025_fulltext.txt` l.171 and l.176] Wyeth gives both "pre-specified precision" and "unknown precision" forms. Use the pre-specified one.
  - a proof that certificates are correct with probability 1, given randomized estimates;
  - an a.s.-halting interleaved search.
- **Endpoints:** [inference] d = 0 and the hard-coded bound u are handled correctly by the "relative interior" wording.
- **Repair:** Label the characterization as a separate proposition, with a proof sketch, outside the refutation's dependency chain.

**3. MINOR: "every admissible game" in the countable-S positive result.**
- **The issue:** [verified: `lean_FiniteGames.lean` l.119, 123] `stageCap` and `rewardGap` are real-valued fields, so there are uncountably many game structures.
- **Why it doesn't matter:** [inference] A policy only needs the rational `payoff` and `counterMove`, which are finite data. So hard-coding works. Say this explicitly.

**4. MINOR: §2.5 should cite a selector-form lemma.**
- **What §2.5 produces:** [inference] The prefix scan gives a 𝒞_O selector with mass 1 only at reachable histories. That is not `Purity`, which needs a mass bound ν at **every** h, and it is not `DetEst`.
- **Why the conclusion survives:** [inference] §2.3 only uses the selector along σ's path, and every history on that path is π*-reachable.
- **Repair:** State §2.3 as: "no 𝒞_O selector with positive π*-mass at every π*-reachable, positive-evidence history". Then derive both ¬DetEst and the tie corollary from it.

**5. MINOR: the LTF line citations were not re-verified.**
- **Which lines:** In R2.2, the LTF citations are lines 152–165 and 188–201. I did not check them.
- **Why it doesn't matter:** [verified: `wyeth2025_fulltext.txt` l.463–487] Wyeth alone settles the independence question. It says replies are "(independently) randomize[d]", and calling the oracle is equivalent to `flip(O(T,x,p))`.
- **Repair:** Drop the LTF citations or check them.

## Attack log on R1 (each step tried, none broke)

1. **G_□ is a valid game.** [verified: `lean_FiniteGames.lean` l.108–125] I checked each field:
   - `counter_zero`: the counter column for early is (0,1), and for late is (1,0).
   - `counter_best_pos`: the other row gets 1.
   - `stageCap`: 0, witnessed by the all-zero column.
   - `rewardGap`: 1, witnessed by the all-one column.
2. **Posterior bound.** [inference] Q(h)/P(h) is a non-negative P-supermartingale that stays at least w. It converges to a finite limit almost surely. So μ's posterior converges to a positive limit, and policy factors cancel because evidence only multiplies opponent moves [verified: l.135–144].
3. **Merging.** [inference] The chain of steps holds:
   - Q ≥ wP gives KL ≤ log(1/w).
   - The sum over t of H-round KL terms is at most H·log(1/w).
   - Pinsker gives a finite sum of TV², so TV_H(t) → 0 almost surely.
   - Conditioning on the modal action (π-probability at least 1/2) at most doubles the TV.

   This needs every kernel of ξ^O to have total mass 1, which complete-then-wrap guarantees.
4. **Block returns.** [inference]
   - The returns are d·r^(N−1) for early and d^N for late.
   - The ratios go to 0 in the right direction on each side of r.
   - The tail d^(N²+2)/(1−d) is negligible against d·r^(N−1). This is exactly why H = N²+2.
   - β is fixed before N. A single μ covers all N, so the prior weight w does not depend on N. This order of quantifiers is correct.
5. **Optimality equality.** [inference] Each supported row's forced value must equal V^π. The modal row is supported, so its forced value of less than 3β/4·B contradicts the forced better row's value of at least β·B.
6. **δ = 0 versus d.** [inference]
   - Optimality at δ = 0 means picking the myopic argmax, which is early, with gap about r^N > 0.
   - Then at discount d, forcing late gives at least β·d^N, which beats r^N plus the error plus the tail.
7. **Escape routes.** [inference] Making the oracle stronger cannot defeat the countability bound. δ is not in the history, and making it part of the game changes the game. [verified: `wyeth2025_fulltext.txt` l.1813–1816] Wyeth says every measure is reflective-oracle-computable for a suitable O, but no single O works for all of them. This is the same countable-versus-continuum structure.

## What is solid

- **G_□ separation lemma.** [inference] Sound for every prior that dominates a computable μ whose kernels are total measures. It does not use reflectivity, so it is robust.
- **Countable positive result.** [inference] Any countable set of discounts can be covered by one O, using cutoffs reserved on a looping machine. [verified: `wyeth2025_fulltext.txt` l.1803–1816]
- **R2.1, Lemma A and C_B: PASS.** [inference] At a query landing exactly on q, the closed bracket keeps either answer valid. Tree rejection sampling never visits a zero-mass prefix.
- **R2.2, Lemma B: PASS.** [verified: `wyeth2025_fulltext.txt` l.464–487] Fresh replies are part of Wyeth's semantics. Memoizing replies would break the lemma, as the analysis says.
- **R2.3, all-δ ¬DetEst: PASS.** [inference] σ stays on π*-reachable histories, since each selected action has mass at least 1/(2m). Bellman iteration leaves a remainder of at most δ^N. E_t decreases to E_∞, which is at least the counter-opponent's weight, so E_(t+N)/E_t → 1 for each fixed N. Taking t → ∞ before N → ∞ is valid.
- **R2.4, normalized value: PASS.** [verified: `wyeth2025_fulltext.txt` l.739] Γ_t = Σ_(i≥t) γ_i, so Γ_t = δ^(t−1)/(1−δ). [inference] That gives coefficients (1−δ)δ^k. At δ = 0, Wyeth's Γ_t is 0 for t ≥ 2, so the separate myopic construction is needed, and the analysis provides it.
- **R2.5, prefix scan: PASS,** with objection 4's rewording.
- **R2.6, criteria wording: correctly identified.** The "probability approximator in 𝒞" requirement in the old Π-form (`H5_COMPLETION_CRITERIA.md` l.50) must fall under the DetEst exception.

**Recommended status line:** "∃O∀δ∀G: refuted (G_□ separation plus countability). ∃O∀δ for a fixed or chosen G such as `rpsGame`: open. Positive: ∃O ∀δ∈S for any countable S." H5 is PARTIAL only if the user takes the ∀G reading.
