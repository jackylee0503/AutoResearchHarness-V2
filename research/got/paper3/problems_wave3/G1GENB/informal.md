# G1GENB — G1 for general finite constant-sum games with constant 2(b² + b⁻¹)

Same statement as G1GEN (gate PASS, proof at `Work/_ref/G1GEN_proof.lean`) with `2(b²+b⁻²)` → `2(b²+b⁻¹)`.
The matching-pennies version is G1BINV (gate PASS, proof at `Work/_ref/G1BINV_proof.lean`): it replaces the
EnergyBound step `f ≤ b d + D ⇒ E Σ f² ≤ 2B(b²+b⁻²)` by `E Σ (b d + D)² ≤ 2b² E Σ d² + 2 E Σ D²` with
`E Σ d² ≤ ln(1/w)/2` (Pinsker + chain rule) and the stopping-time energy `E Σ D² ≤ ln(1/w)/(2b)`
(`Paper3.StoppingEnergy.stopping_energy` (i), library `Library/GrainOfTruth/Games/StoppingEnergy.lean`, matching pennies).
For general finite games the stopping-time energy bound must be re-proved for the payoff-only game structure of G1GEN
(its proof — geometric stopping time τ with P(τ>t)=δ^t, played value = E[reward at τ], Pinsker on the stopped path law,
KL chain rule — uses only measure kernels, dominance and payoffs in [0,1]); port it from StoppingEnergy.
