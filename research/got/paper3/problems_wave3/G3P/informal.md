# G3P — G3 with pinned witnesses and the pointwise gap profile

Same as G3 / LOWER (proved; library `Library/GrainOfTruth/Games/MutualLower.lean`, read its proof) plus:
(a) the best-constant witness histories have length exactly `N` (the last scripted prefix);
(b) pointwise: along every actual-play history of positive probability (positive column mass, row actions of positive probability), the stage saddle gap is
`1` before depth `N` and `0` from depth `N` on. Both are facts about the LOWER construction (scripted deterministic
column for `N` rounds, then equilibrium); extract them from the existing proof's lemmas (it already computes `g` on the
scripted histories to get the sum identity).
