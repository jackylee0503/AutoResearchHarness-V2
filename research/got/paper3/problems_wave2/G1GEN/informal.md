# G1GEN — G1 for general finite constant-sum games (payoff-only structure)

This is a TRANSPORT of an existing proof. `Paper3.MutualFinite.mutual_finite` (full proof source at
`Work/_ref/MutualFinite_proof.lean` in this lean_proj — NOT importable, copy from it; proved for the library class `RewardableZeroCounterGame`) never uses
the class's extra fields (`counterMove`, `counter_zero`, `counter_best_pos`, `stageCap*`, `rewardGap*`,
`row_rewardable`). Every definition in this problem's header is copied verbatim from
`FiniteGames.lean` (`percept`, `historyMass`, `evidence`, `nextMass`, `predictReal`, `finiteValue`; `normalizedValue` =
`(1−δ)·⨆ finiteValue`), `ActualPlayCount.pathSum`, `ZeroSumGen.DominatesKernelGame`/`EpsOptimalOnPathGame`, and
`MutualFinite.saddleGap`, with the game type replaced by `PGame`.

Plan:
1. Copy the proof of `mutual_finite` and every library lemma it depends on that mentions `RewardableZeroCounterGame`
   (MergeN's `kl_merge_n` chain, ZeroSumGen.Aux_target `bellman`/`normalized_bounds`/`stage_bounds`/`from_to`/
   `transpose_child`/`kernel_dom_real`/`policy_finite`, ApproxBoundary.Aux_target `point_*`, `trunc*`, `mass_step`,
   FiniteGames `finite_evidence_step`, `finite_value_bounds`, …) into the attempt file, replacing the structure by `PGame`
   (`G.payoff_nonneg`, `G.payoff_le_one` are the only fields needed).
2. Where a library lemma takes `[NeZero m]` or uses `G.counterMove`, check whether the usage is essential; in the
   MutualFinite chain it is not (verify by grep).
3. Alternative shortcut worth trying first: prove a generic "equivalence" — for any `PGame G` the copied definitions
   satisfy the same recursion identities as the library ones (they are definitionally the same terms), so many lemma
   proofs go through by `simp only [PGame.historyMass, …]` + copied tactic scripts.
