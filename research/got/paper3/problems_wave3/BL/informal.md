# BL — local modification lemma (B-L), KFG-conditional

References in `Work/_ref/`: `S2B_proof.lean` (KFG fixed point for step ROs), `BA_proof.lean` (pinned variant: crossing of
a non-halting machine fixed to `c`), `S2A_proof.lean` (semantics lemmas).

1. Locality of semantics: `hp O M x b n σ` depends only on `O` restricted to queries that `M` can issue (queries
   `q = nodeAt M x σ'` reachable from `σ`). If `M ∉ D` and `D` is query-closed, every query `M` issues is about a machine
   NOT in `D` (else `M ∈ D`). Hence if `O'` agrees with `O` on all queries about non-`D` machines, then
   `outProb O' M = outProb O M` for every `M ∉ D` (induction on depth `n`).
2. Frozen fixed point: run S2B's KFG argument on the space of (crossing points, answers) for the `D`-coordinates only
   (pairs `(T, x)` and queries `(T, x, p)` with `T ∈ D`), with every non-`D` answer frozen to `O`'s value. The
   correspondence uses `outProb` of `D` machines under the combined oracle (D-part variable, non-D part frozen); its
   values are nonempty/convex/closed-graph exactly as in S2B. Pin `(T*, x)`'s crossing to `c` as in BA (allowed since
   `λ_{T*} = 0` under every oracle). The fixed point `O'_D` gives `O'` := `O'_D` on `D`-queries, `O` elsewhere.
3. Step reflectivity of `O'`: for `T ∈ D` from the fixed point; for `T ∉ D` the crossing point of `O` at `(T, x)` still works
   because `outProb O' T x = outProb O T x` (step 1) and `O'` = `O` on those queries.
