# NVA12D — NVA12 with δ > 0

Same as NVA12 (proved; library `Library/GrainOfTruth/Games/ForcedMixingNV.lean`, read its proof) with `0 ≤ δ` replaced by
`0 < δ` in both parts. The δ = 0 witness used myopic optimality. Key fact for δ > 0: if every prior component's column
kernel ignores the row's OWN actions (depends only on past columns), the row's actions do not affect future
predictions, so the Bayes-optimal policy is MYOPIC at every discount: at each history play the action with larger
posterior-predicted one-step payoff (ties: anything). Prove `normalizedValue P ρ δ h ≤ normalizedValue P π δ h` by the
Bellman recursion: the continuation value after `h·(a,c)` does not depend on `a` beyond its own optimum, and the stage
term is maximized by `π`. Then pick `δ` small (e.g. `δ = 1/2^m`) with `L` such that `δ^L ≤ (1 − max t (1−t))/4`
(resp. `≤ κ/4`); `detcapDepth` grows with `L` but the binding witness `u` of NVA12 stays inside the region (check the
depth bound, or choose the components so binding happens at depth 1).
