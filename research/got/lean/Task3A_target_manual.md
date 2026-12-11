# Task 3A target — manual assembly (2026-12-11 00:40 CET)

`Task3A_target_manual.lean` proves `Task3ARelativizedStatement` (got-batch3b `problems/P1/Target.lean`,
same statement as got-batch3 P1) with no `sorry`; axioms `[propext, Classical.choice, Quot.sound]`.

Gate: `gate verify-root --side target` on an APFS clone of lean_proj (attempt `Work/MANUAL3A/Attempt.lean`)
→ **PASS**: locks_intact, lint_clean, comparator, paranoid, axioms_ok, non_vacuity all true
(gate_sha 7af3fbf, Lean 4.36.0).

Assembly (no new mathematics):
1. Header = Target.lean lines 1–77 (identical in both node files).
2. `task3a_near_one_all` = got-batch3 node **P1.n11** (`n8_dense_gap_case_ge3`, gate PASS) with two hypotheses
   deleted: `(hn : 3 ≤ n)` (used only to rebuild the `NeZero n` instance already in scope) and the density
   hypothesis (introduced as `_hdense`, never used). Its proof is the relativized Task1b2
   `n8_uniform_deviation_without_randomizing_history`, which never needed either.
3. `task3a_bounded_discount_gap` = got-batch3 node **P1.n2** verbatim (gate PASS).
4. `target`: δ ≥ δ₁ from 2, δ < δ₁ from 3, ε = min.

So got-batch3 had already proved the whole theorem; its PARTIAL came from the blueprint keeping n11 under a
`n ≥ 3` split, leaving the n = 2 sibling (n13) open although n11's proof covers every n.
Harness lesson: at assembly, check whether a proved node's extra hypotheses are actually used.

Library (2026-12-11, experiment-workspace 9daac3e): this file is `Library/GrainOfTruth/Games/Task3A.lean`
(namespace `GrainOfTruth.Games.Task3A`). `OracleXImpossibility.lean` composes it with got-batch3 P2 into
`oracle_relativized_impossibility` (∀ X) plus `oracle_x_non_vacuity_and_sharpness`; both pass
`lake comparator --paranoid`, and the Library is re-locked with `gate lock --library`.
