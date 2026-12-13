# G1BINV — G1 (matching pennies, two Bayesian players) with the improved b⁻¹ patience constant

Same statement as `Paper3.MutualTwo.mutual_two` (library `Library/GrainOfTruth/Games/MutualTwo.lean`) with the
constant `2(b² + b⁻²)` replaced by `2(b² + b⁻¹)`.

Proof plan: replay the MUTUAL2 proof (read it in the library file), but where it bounds each player's response gap by
the energy bound `f ≤ b·d + D ⇒ E Σ f² ≤ 2B(b² + b⁻²)` (EnergyBound) — with `D` the played-value simulation gap and
`d` the one-step TV/Pinsker gap — use instead the sharper split:
`E Σ (b d + D)² ≤ 2 b² E Σ d² + 2 E Σ D²`, with `E Σ d² ≤ ln(1/w)/2` (Pinsker + KL chain rule, MergeN / FairResponse) and
`E Σ D² ≤ ln(1/w)/(2b)` — the stopping-time energy bound, `Paper3.StoppingEnergy.stopping_energy` part (i)
(library `Library/GrainOfTruth/Games/StoppingEnergy.lean`, `G2Statement`). That gives `(b² + b⁻¹) ln(1/w)` per player.
Column player: apply the same bound in its own coordinates (game `G₂`, prior `P₂`, kernel `p1AsOppGen π₁`) — MUTUAL2
already transports the column's bound to row coordinates; StoppingEnergy (i) is stated for `matchingPenniesGame`, so
for the column game either (a) note `G₂` is matching pennies up to relabelling `1 − u` (check how MUTUAL2 handles this)
or (b) reprove (i) for `G₂` by the same argument (the proof only uses the measure-kernel/dominance structure).
Finally `[b g − ε₁ − ε₂]_+ ≤ [f₁ − ε₁]_+ + [f₂ − ε₂]_+`, `(x+y)² ≤ 2x² + 2y²`, and `ln(1/w₁) + ln(1/w₂) = ln(1/(w₁w₂))`.
