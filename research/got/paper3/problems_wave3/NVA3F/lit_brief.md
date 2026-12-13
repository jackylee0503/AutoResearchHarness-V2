# NVA3 literature brief
- `ActualPlayTie.A3TieStatement` (Thm 4.1) hypotheses; R2_STATEMENT_AUDIT.md notes the shipped A3 NV is degenerate (w = 1, count 0).
- Helper lemmas: `ApproxBoundary.Aux_target` (`point_evidence`, `point_predict`, `predict_sum`, `trunc`, `trunc_step`, `trunc_tendsto`, `mass_step`),
  `ZeroSumGen.Aux_target` (`bellman`, `avg`, `row_sum`), `MatchingPenniesDiscountCountability.Aux_target` (`uniform_value`, `normalized_bounds`).
- Template for "predictive 1/2 everywhere ⇒ all values equal": NV `value_half` in got-batch26 FAIR (δ = 0); NVA12 (got-batch28, `ForcedMixingNV.lean`) for two-component priors.
