# S2F — literal optimal agent machine (WHLT Thm 18, matching pennies)

Header: machine semantics from `Library/GrainOfTruth/Games/LiteralS2A.lean` (`outProb`, `hp`, `nodeAt`), step reflective
oracle, completion `cr`, history encoding `enc` (2 bits per round), machine kernels, literal prior `zeta cr`, `policyOf`.
Reference proofs (if present in `Work/_ref/`): `S2A_proof.lean` (semantics lemmas), `S2C_proof.lean` (bisection sampler
built as a genuine `Code` via `Primrec` + `Nat.Partrec.Code.exists_code`; uniqueness of crossing points; C3),
`S2E_proof.lean` (rejection sampler), `S1KFG_proof.lean` (Bellman: `value`, `evaluate`, `compare`, `greedy_optimal`).

## Construction
`A` (by Kleene's recursion theorem, `Nat.Partrec.Code.fixed_point₂`, A knows its own code): on input `x = enc h`, ask ONE
oracle query `(D_A, x, 1/2)` and output the answer bit. So `A` halts surely: `outProb O A x true = O(D_A, x, 1/2)`,
`outProb O A x false = 1 − O(D_A, x, 1/2)` (one query node then output nodes) — the halting clause is immediate.

`D_A` on input `x = enc h` (decode `h`): (1) sample `T` from the ζ-posterior at `h` by rejection (prior `2^{-(n+1)}` by
coins; replay `h`'s rounds, drawing each column bit from `λ̄_T(·|enc prefix)` with the bisection sampler of S2C;
restart on mismatch with the observed column) — accepts w.p. `evidence(h)/1 > 0`; (2) flip a fair coin `a ∈ {0,1}`;
(3) roll out from `h`: first action `a`, later actions by running `A` (its own code) on the encoded current history,
column bits by `T`'s bisection sampler; stop after a geometric number of rounds `K` (`P(K ≥ k) = δ^k`, `δ` rational ⇒
exact coin sampling); let `r` = reward of the last round; (4) output `r` if `a = 1`, `1 − r` if `a = 0`.
Then `P(D_A(x) = 1) = (1 + Q₁(h) − Q₀(h))/2`, `Q_a(h)` = normalized discounted value of "play `a`, then follow `π_A`"
under the ζ-posterior at `h`; `D_A` halts a.s. when `evidence(h) > 0` (A halts surely, samplers halt a.s., K < ∞ a.s.).
By C3 the crossing point of `(D_A, x)` is `(1+Q₁−Q₀)/2`, so the step property gives: `Q₁ > Q₀ ⇒ O(D_A,x,1/2) = 1 ⇒
π_A(1|h) = 1`; `Q₁ < Q₀ ⇒ π_A(1|h) = 0`. Hence `π_A` is greedy w.r.t. its own Q-values at every positive-evidence h.

## Optimality (abstract part, reuse S1KFG Bellman section)
Greedy w.r.t. own values ⇒ `weighted π_A = evaluate π_A (weighted π_A) = max_a action(weighted π_A)`, i.e. the weighted
value of `π_A` solves the Bellman OPTIMALITY equation; by `compare` (contraction, bounded by evidence) it equals `value`
(the optimal value), and `greedy_optimal` gives the statement. Zero-evidence histories need no constraint (they carry
weight 0 in `weighted`/`action`).

## Bridge lemmas you must prove
- `historyMass (machKernel cr T) h` = product of `bern (cr T (enc prefix)) (obs)` ⇒ matches what the rejection sampler
  accepts; reward consistency: `matchingPenniesGame` reward is `1[a = c]`, `enc` drops it; histories whose recorded
  reward is inconsistent have `historyMass = 0` (check the library definition).
- `Q_a` as a formula: `action P δ (weighted π_A) h a / evidence h` (S1KFG `action`, `weighted`), and the probability
  of `D_A`'s output equals the corresponding infinite series — prove by the renewal / geometric-horizon identity
  `E[r_K] = (1−δ) Σ_k δ^k E[r_k]` and induction on depth for `hp`.
