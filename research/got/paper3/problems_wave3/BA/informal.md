# BA — two distinct step reflective oracles (B-a), KFG-conditional

Reference proofs in `Work/_ref/`: `S2B_proof.lean` (KFG ⇒ ∃ step reflective O: the fixed-point space of
(crossing points, answers) with the box correspondence), `S2C_proof.lean` (building genuine codes via `Primrec` +
`Nat.Partrec.Code.exists_code`), `S2A_proof.lean` (semantics lemmas).

1. `T*`: a code that never halts — e.g. one whose node computation diverges on every input, or whose output never
   decodes (`nodeAt T* x σ = none` ⇒ `hp … = 0` at every depth ⇒ `outProb = 0` for both bits).
2. Pinned existence: rerun the S2B fixed-point argument with the crossing-point coordinate of every pair `(T*, x)`
   restricted to the single value `c ∈ {0, 1}`. Since `λ_{T*}(1|x) = λ_{T*}(0|x) = 0` under EVERY oracle, the allowed
   interval `[λ1, 1 − λ0] = [0, 1]` always contains `c`, so the pinned correspondence keeps nonempty convex values and a
   closed graph; KFG gives `O^c` with crossing `c` at `(T*, x)`. Step property: `c = 0` ⇒ `O(T*, x, 1/2) = 0`;
   `c = 1` ⇒ `O(T*, x, 1/2) = 1`. (Alternative without re-running KFG: take any step RO `O` from S2B and MODIFY it only on
   the queries `(T*, x, p)` — valid iff no other machine's law depends on them, which is false in general (machines
   that query `T*`); so re-running the fixed point with the pin is the robust route.)
3. `M`: node `query (T*, x, 1/2)` at `σ = []`, then `out b` at `σ = [b]`. Then `outProb O M x true = O(T*, x, 1/2)` and
   `outProb O M x false = 1 − O(T*, x, 1/2)` (depth-2 computation, `⨆` of a monotone sequence that is constant from 2).
