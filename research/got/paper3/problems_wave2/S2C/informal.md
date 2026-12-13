# S2C — completion, C3, bisection sampler

Machine model and `IsStepReflective`: see header. S2A/S2B proofs (semantics lemmas: `hp` monotone, bounds, `outProb`
as limit) — S2A proof source at `Work/_ref/S2A_proof.lean` (copy what you need).

(i) Uniqueness: if `c < c'` pick rational `p ∈ (c, c')`: first condition gives `O(T,x,p) = 0` (p > c), second gives `= 1`.
(ii) C3: from `IsStepReflective` there is a crossing point `c₀` with `λ1 ≤ c₀ ≤ 1 − λ0 = λ1`, so `c₀ = λ1`; by (i) `c = c₀`.
(iii) Sampler. Program `S` (depends on `T`): keep a dyadic interval `[a, b] ∋ U` for a uniform `U` (initially [0,1]).
Loop: query `(T, x, b)`; if answered 1, output 1 (then `b ≤ c`, and `U < b` a.s.); query `(T, x, a)`; if answered 0,
output 0 (then `a ≥ c`, `U > a` a.s.); else flip a coin and halve the interval. With crossing point `c`:
P(output 1) = P(U < c) = c, P(output 0) = 1 − c, P(no halt) = 0 (the loop continues only while `c ∈ [a,b]`, whose
length halves each round). Formal side:
- The program: node function `node(x, σ)` decodes `σ` (answers so far, a fixed interleaving: answer-to-query-b,
  answer-to-query-a, coin, …) and returns the next node; it is primitive recursive in `(T, x, σ)`, so by
  `Nat.Partrec.Code.exists_code` (and `Primrec`/`Computable` closure lemmas) there is a code `S` with
  `S.eval = fun n => node (decode n)` (encode the node as in `decodeNode`). Since `S` must work for each fixed `T`, it
  suffices to build `S` for each `T` (non-uniform existence is what the statement asks).
- Probabilities: prove by induction on the depth `n` an explicit formula for `hp O S x true n σ_k` at the state after k
  rounds with interval `[a_k, b_k]`, then take `⨆ n`: `hp → length-weighted` measure of `{U < c}`.
  Equivalent recursion: `f(a,b) = P(out 1 | interval [a,b])` satisfies `f = 1` if `O(b)=1`-branch …; show
  `f(a,b) = (clamp(c, a, b) − a)/(b − a)` in the limit. Ties at dyadic points: `O(T,x,b)` is randomized only if `b = c`;
  both branches still give the correct limit (if answered 0 at b = c, the next rounds continue and still output 1 with
  the right probability since `U < c` a.s.).
