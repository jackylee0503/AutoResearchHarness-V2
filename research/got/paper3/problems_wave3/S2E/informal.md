# S2E — the universal mixture's posterior predictive as one oracle machine

Machine model, `IsStepReflective`, `Cross`: see header. Prior `w T = 2^{-(encode T+1)}`, `Σ_T w T = 1`
(`Encodable.encode : Code → ℕ` is a bijection, `Denumerable Code`).

**Positivity.** The code `F` whose node function is constantly `coin`-then-`out` (one fair coin, output it) halts a.s.
with `λ1 = λ0 = 1/2` on every input, so by C3 (`λ1 ≤ c ≤ 1 − λ0`) `cr F y = 1/2` for all `y`, hence
`chain cr F [] h = 2^{-|h|} > 0` and the normaliser is `≥ w F 2^{-|h|} > 0`. All terms are in `[0,1]`
(`0 ≤ cr ≤ 1` because `λ ≥ 0`, crossing bounds), so the sums are summable (dominated by `w`).

**Machine `Q` (rejection sampler).** On input `h`, repeat: (1) sample `n` with `P(n) = 2^{-(n+1)}` by flipping coins
until the first `true` (n = number of `false`s), let `T = decode n`; (2) for `i = 0..|h|-1`, draw a bit `B_i` from
`λ̄_T(·| h.take i)` with the oracle bisection sampler (S2C(iii): query `(T, y, b)`, `(T, y, a)` on a dyadic interval,
halving with a coin; halts a.s., outputs 1 w.p. exactly `cr T y`); if some `B_i ≠ h[i]`, restart the round;
(3) otherwise draw the final bit from `λ̄_T(·|h)` the same way and output it.
One round accepts with probability `Z = Σ_T w T chain cr T [] h > 0` and outputs `1` (accepted) with probability
`N₁ = Σ_T w T chain cr T [] h cr T h`; rounds are i.i.d., so `P(out 1) = Σ_k (1 − Z)^k N₁ = N₁/Z`, similarly for 0,
and `P(no halt) = 0`.

**Formal side.**
- Compile once: for a node function `f : List Bool → List Bool → Node` (input `x`, history `σ`) that is computable
  (via `Primrec`/`Computable` on the encodings), `Nat.Partrec.Code.exists_code` gives `Q` with `nodeAt Q x σ = some (f x σ)`.
  `Q`'s history `σ` is the raw answer string; the control state (round, current `T`, interval, index `i`) is a
  computable function of `(h, σ)` by replaying `σ`.
- Probability: `hp` is monotone in the depth; prove `outProb` satisfies the one-round renewal equation
  `P₁ = N₁ + (1 − Z) P₁` by splitting `hp` at the end of the first round (a "sequential composition" lemma for
  `hp`: a sub-machine that halts a.s. with law `μ` followed by a continuation depending on its output).
  Bisection sub-sampler law: by induction on depth, `hp` of the sampler from interval `[a,b]` tends to
  `(clamp c a b − a)/(b − a)`.
- Ref material (if present): `Work/_ref/S2A_proof.lean` (semantics lemmas), `Work/_ref/S2C_proof.lean` (sampler).
