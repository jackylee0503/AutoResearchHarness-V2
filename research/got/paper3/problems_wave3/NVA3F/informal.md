# NVA3F — non-vacuity of Theorem 4.1 with a FORCED non-tie

Same as NVA3 (gate PASS; proof at `Work/_ref/NVA3_proof.lean`) plus: every on-path exactly optimal policy under `P`
strictly prefers one action at the root. In NVA3's instance every policy is optimal (the audit's objection).

Design: make the prior's ROOT prediction asymmetric so action 1 (match column 1) is strictly better at the root:
both components (or the mixture) give column `1` probability `q > 1/2` at the root. Row payoff `1[a = c]`: the first-stage
value of action 1 is `q`, of action 0 is `1 − q`; make every continuation value independent of the root action
(e.g. after round 1 both components are i.i.d. fair coins, so every continuation policy has value `1/2·…`), hence
`Q(1) − Q(0) = (1−δ)(2q − 1) > 0` at the root and every optimal policy must play `1` w.p. 1 there (`(ρ [] 1) = 1 ≠ 1/2`).
Truth/dominance: `π` plays `1` at the root (non-tie, count 1) and `1/2` afterwards (ties: all continuations optimal);
`ν` = threshold-½ opponent of `π`: column `0` at the root (π(1) = 1 > 1/2 ⇒ the opponent mismatches), fair coin or any
measure behaviour at ties consistent with `ThresholdHalf` afterwards. Dominance `evidence ≥ w · mass(ν)`: the
mixture puts mass `1 − q > 0` on column 0 at the root, so `w ≤ (1−q)`·(ratio afterwards); pick components:
`K₁`: root column 1 w.p. 1, then fair; `K₂`: root column 0 w.p. 1, then copies `ν`'s later law; weights `(α, 1−α)` with
`α > 1/2` (so `q = α > 1/2`), `w = 1 − α ∈ (0,1)`, binding at `h = [(1, col 0)]` (evidence = `(1−α)·1·…`).
Check `ThresholdHalf` and the measure-kernel conditions exactly as in NVA3's proof; reuse its lemmas.
