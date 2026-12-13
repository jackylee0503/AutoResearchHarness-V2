# S2ZETA — single-component dominant ζ = λ̄^O_Q (S2 as ordered)

Header = S2F's (machine semantics from `Library/GrainOfTruth/Games/LiteralS2A.lean`, `enc`, `machKernel`, `zeta` =
mixture over all codes, `policyOf`) plus `zeta1 cr Q` := single-component prior with kernel `machKernel cr Q`.

Available PROVED library results you may import and use (they use their own verbatim copies of these definitions; the
copies are definitionally equal, so `exact` / `by exact` transports between them — this is how
`Library/GrainOfTruth/Games/LiteralBridgeFinal.lean` composes S2F with S2H):
- `Paper3.LiteralS2F.optimal_agent` (module `Library.GrainOfTruth.Games.LiteralS2F`): for rational δ, every step RO
  and completion, an agent `A` halting on every `enc h` and optimal under the MIXTURE `zeta cr`. Use it for `A`.
- `Paper3.LiteralS2E.mixture_sampler` (`LiteralS2E`): a rejection-sampler machine for the posterior predictive of a
  mixture over all codes (sequence version — every bit predicted). Its construction is the template for `Q`.
- `Paper3.LiteralS2C.completion_sampler` (`LiteralS2C`): bisection sampler for `λ̄_T`, crossing uniqueness, C3.

Plan.
1. `Q` (action-conditional rejection sampler): on input `enc h` (decode `h`: rounds = (row action bit, column bit)),
   sample `T` from the prior `2^{-(n+1)}` by coins, replay `h`'s rounds drawing each COLUMN bit from `λ̄_T(·| enc prefix)`
   with the bisection sampler (row action bits are given, not sampled), restart on mismatch with `h`'s column bit;
   on acceptance draw the next column bit from `λ̄_T(·|enc h)` and output it. Accept prob per round = mixture
   evidence of `h` (up to the reward-consistency factor) `> 0`, so `Q` halts a.s.; output law = Bayes posterior
   predictive `Σ_T w_T λ̄_T(h) λ̄_T(1|h) / Σ_T w_T λ̄_T(h)` (renewal argument as in S2E). By C3 the crossing point
   `cr Q (enc h)` equals this predictive.
2. Evidence equality (ii): induction on `h`: `historyMass (machKernel cr Q) (h ++ [r]) = historyMass … h ·
   bern(cr Q (enc h))(obs r)` (check the library's `historyMass` recursion and its reward-consistency factor), and the
   mixture evidence satisfies the same recursion with the posterior predictive (Bayes, chain rule); zero-evidence
   prefixes: both sides 0 from then on.
3. Dominance (iii): `wt T · historyMass (machKernel cr T) h ≤ Σ_T' … = evidence (zeta cr) h = evidence (zeta1 cr Q) h`.
4. Optimality (iv): values under a prior depend on the prior only through the evidence of histories (check the
   library's `normalizedValue` / `finiteValue` definitions: they are sums over extensions weighted by evidence);
   evidence equality at all histories ⇒ `normalizedValue (zeta1 cr Q) = normalizedValue (zeta cr)`, then S2F.
