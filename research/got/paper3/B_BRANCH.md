# B branch: oracle mismatch (continuation order §B), working notes

Status of this file: research notes, not paper text. Contract: B0_CONTRACT.md, frozen as **v1.0 on 2026-12-13**
(no change to the v0.1 fixed items; the freeze only means later edits bump the version and invalidate earlier B results).

Definitions follow B0_CONTRACT §1–§2 and LEDGER_0 D1–D20. "RO" = step reflective oracle (WHLT Def 7/32).
`q^O_{T,x}` = crossing point of `p ↦ O(T,x,p)`.

## B-a. Two actual distinct oracles (order: "seek two actual distinct oracles before a convergent sequence")

**Claim B-a (PAPER_PROOF, sketch level, needs review).** There are two limit-computable step ROs `O⁰ ≠ O¹` such that the
fixed templates `A_i` (same code, weights, δ) produce different predictive measures `ζ^{O⁰} ≠ ζ^{O¹}`.

Proof sketch.
1. Let `T*` be a machine that makes no oracle query and never halts. For every oracle, `λ^O_{T*}(1|x) = λ^O_{T*}(0|x) = 0`,
   so the RO conditions put no constraint on `q^O_{T*,x}` (any value in [0,1]; WHLT App C notes this freedom).
2. Pinned existence. Fix `c ∈ {0, 1}` and restrict the RO correspondence by pinning `q_{T*,x} := c` for every `x`. The pinned
   coordinate's constraint set was all of [0,1], so the restricted correspondence still has nonempty convex closed values and a
   closed graph; the fixed-point argument (WHLT App C, Kakutani–Fan–Glicksberg) gives an RO `O^c` with `q^{O^c}_{T*,x} = c`.
3. Limit-computability. WHLT App D enumerates finite partial oracles and refines; adding the computable constraint "answer
   queries about `T*` by crossing point `c`" is a decidable restriction on each finite stage, and the compactness argument of
   App D goes through unchanged (to check: App D's stage-wise consistency test must accept the pinned value; it does, because
   step 1 shows the pinned value is consistent with every finite stage).
4. Distinctness of behaviour. Let `M` be the machine "query `O(T*, x, 1/2)`, output the answer as the column". It halts, so it is
   proper and has prior weight `w_M > 0`. Under `O⁰` it plays column 0 forever, under `O¹` column 1 forever. Hence the
   mixtures `ζ^{O⁰}` and `ζ^{O¹}` differ at every history (the `M`-component's contribution differs), so the templates differ.
   Whether the PLAY of `A_i` differs is a further question: it does if some history has `ζ` predictions on opposite sides of
   1/2. Not needed for B-a.

What B-a is NOT: the two oracles are not close in the metric `d` of B0 §2 (they differ on a fixed coordinate), so this is not
the convergent sequence `O_n → O` that B1 needs. It establishes non-uniqueness only.

## B-b. Positive theorem under cross-dominance (order: "test the positive theorem under cross-dominance using G")

**Claim B-b (corollary of G1-bin, Lean-backed modulo the semantic bridge).** In binary matching pennies at the fixed `δ`,
consider any profile `(A₁^{O}, A₂^{O′})` in which each template is globally exactly optimal under its own predictive measure
(automatic: B0 §1 "개별 최적성", WHLT Thm 18/19) and **cross-dominance** holds:
`ζ^{O} ≥ w₁ · σ(A₂^{O′})` and `ζ^{O′} ≥ w₂ · σ(A₁^{O})` as measures on histories, `w₁, w₂ > 0`, all components measures.
Then the saddle gap `g` along actual play satisfies `E Σ_t [b·g(H_t)]² ≤ 2(b² + b⁻²) ln(1/(w₁w₂))`
(`Paper3.MutualTwo.mutual_two` with `ε₁ = ε₂ = 0`), hence `Σ_t g(H_t)² < ∞` and `g(H_t) → 0` almost surely
(PATHAS-style a.s. upgrade; Lean pending).

Consequence for B1. The B1 event `E_c = {limsup (reg₁ + reg₂) ≥ c}` measures continuation regret, not the saddle gap; the
saddle gap upper-bounds the one-shot part only. So B-b does not by itself give `Pr(E_c) = 0`. It does show: **any mismatch
example whose stage behaviour has a persistent saddle gap must break cross-dominance.** This is the B0 §4.2 branch point made
quantitative.

## B-c. Next obstruction (recorded per order)
1. A convergent sequence `O_n → O` with `O_n ≠ O`: pinning (B-a) changes a fixed coordinate. A sequence needs pinned machines
   `T*_n` with indices → ∞ (so `d(O_n, O) ≤ 2^{-j(n)} → 0`). This is plausible by the same pinning argument, PROVIDED the base
   oracle `O` and `O_n` can be chosen to AGREE on all coordinates of index < j(n). The App C fixed point does not preserve finite
   answers (B0 §4.1 warning). Need: a "local modification" lemma: if `O` is an RO and `T*` is free, there is an RO `O'` agreeing
   with `O` on every query whose machine does not (transitively) query `T*`. Unproved; this is the main open step.
2. Cross-dominance must FAIL for the mismatch profile. `A₂^{O_n}`'s policy is `O_n`-computable; whether it is dominated by
   `ζ^{O}` depends on whether its behaviour is reproduced by some `O`-machine. If the modification of step 1 only affects
   machines that query `T*_n`, then `A₂^{O_n}` differs from `A₂^{O}` only through those, and an `O`-machine with `T*_n`'s
   pinned value hard-coded may reproduce it, which would RESTORE cross-dominance and, by B-b, kill the saddle-gap route.
   This is the concrete tension for B1.
3. Regret vs saddle gap: the order's continuation-regret claim must control off-path deviations separately (stopping at the
   first large saddle gap within a fixed lookahead, finite likelihood-ratio transfer). Not started.


## B-c.1 update (2026-12-13): local modification lemma, and where it stops

**Lemma B-L (local modification, PAPER_PROOF sketch).** Let `O` be a step RO and `T*` a free machine (no queries, never
halts). Let `D` be the *static dependency closure* of `T*`: the least set of machines containing `T*` and every machine
whose code has a query node (on any input, on any branch) about a machine in `D`. For every `c ∈ [0,1]` there is a step RO
`O'` with `q^{O'}_{T*,x} = c` for all `x` and `O'(q) = O(q)` for every query `q` about a machine outside `D`.
Proof. A machine outside `D` queries only machines outside `D` (else it would be in `D`), so its output law depends only on
`O` restricted to non-`D` queries; keep those coordinates equal to `O` — they remain consistent. Run the S2B fixed-point
argument on the `D`-coordinates only (crossing points and answers about `D` machines), with the non-`D` coordinates frozen
and `T*`'s crossing pinned to `c`; values stay nonempty/convex and the graph closed, so KFG gives the `D` part. ∎

**Why this does not yet give `O_n → O`.** Any machine that samples over ALL codes (the universal-prior machine `Q` of
`ζ^O`, hence every template `A_i`) statically references every `T*_n`, so it lies in every `D_n`. The modification is
therefore free to move low-index coordinates (queries about `Q`, `A_i`), and nothing forces the new fixed point on
`D_n` to be near `O`: fixed-point sets of correspondences are upper- but not lower-hemicontinuous in parameters.
**Refined obstruction (B-c.1′):** find, for the pinned problem, a fixed point near `O` on the `D_n`-coordinates —
e.g. via a quantitative stability argument exploiting that `T*_n` enters `Q`'s output only with weight ≤ 2^{-n}
(so the crossing points of `Q`-queries move by ≤ O(2^{-n}) IF the rest is held fixed), plus a selection that keeps
answers at rationals away from crossing points unchanged. The difficulty is the feedback loop
`Q → A_i → (queries about A_i) → Q`. No construction yet.

Status: B0 FROZEN (v1.0); B-a PAPER_PROOF (sketch, review needed); B-b corollary (Lean-backed core); B1 OPEN, obstruction B-c.1′ (stability of the pinned fixed point) and B-c.2.

## B-c.1″ (2026-12-13): why static closure is too coarse, and the precise remaining obstruction
- B-a is now PROVED_LEAN (got-batch47, KFG-conditional, machine level). B-L (static local modification) is in the
  harness (got-batch49). Neither gives non-isolation (B0-L5): the static closure `D_n` of a pinned `T*_n` contains every
  machine that samples codes and queries them (the universal-prior machine `Q`, the templates `A_i`, the value
  comparators `D_A` of S2F), because those machines have a query node about `T*_n` on SOME branch. Their coordinates
  have small indices, so B-L lets them move arbitrarily.
- Quantitative refinement (paper level, unproved): `Q` reaches a query about `T*_n` only on branches of probability
  `≤ 2^{-(n+1)}`, so with all other answers held fixed, `λ_Q` moves by `≤ 2^{-(n+1)}`. The induced crossing points move
  by `O(2^{-n})` ONLY IF the fixed point can be selected continuously in the pinned value (lower hemicontinuity of the
  fixed-point set — not available from KFG).
- Even with continuous selection, a metric-small move is blocked at RATIONAL crossing points: if `c = λ̄_Q(1|x)` equals a
  rational `p` with small index (symmetric instances give `c = 1/2`), then `O(Q, x, p)` is a free tie coordinate that a
  nearby oracle must keep EXACTLY (a crossing moved by any `η > 0` forces the answer at `p` to `0` or `1`). So non-isolation
  needs fixed points whose small-index crossing points are either irrational or preserved exactly.
- Next obstruction for B1 (handoff): **construct `O_n → O` (metric of B0 §2) with `O_n ≠ O` among step ROs**, i.e.
  prove B0-L5. Candidate route: start from an `O` whose crossing points at all small-index coordinates are NOT at
  small-index rationals (a genericity choice inside the fixed-point argument), then use the quantitative bound above
  plus a selection theorem (e.g. Browder's continuation of fixed points for a one-parameter family) on the finite
  set of small-index coordinates. No construction yet; cross-dominance (B-c.2) is untested until then.
- **Correction (Fable red-team MAJOR-3, 2026-12-13): the genericity route above is RULED OUT.** The S2F agent template
  queries `(D, x, ½)`, and forced mixing produces exact ½ crossings in every subtree, so ½-ties at small-index coordinates
  are structural, not avoidable by choice of `O`. Any `O_n → O` must preserve them exactly. Remaining route: perturb only
  coordinates outside the agent's query closure, with a `2^{-n}` influence bound and a selection theorem that keeps all ½-ties.
