# TEPS — moving target inside one oracle, ε > 0, reward-consistent hit

Header: the same-O `SamplerAlgebra` of TSAMP (premises only). Reference proof of the ε = 0 version (TSAMP, gate PASS):
`Work/_ref/TSAMP_proof.lean`. Library theorem used there: `GrainOfTruth.Games.MovingTarget.moving_target`
(`A2TargetStatement`, file `Library/GrainOfTruth/Games/MovingTarget.lean`) — it ALREADY handles global ε-optimality and
targets in `[ε+κ, 1−ε−κ]`, with depth `detcapDepth 2 w 1 (1−ε−κ) ε L`.

Plan.
1. Column machine: `C := hardcode s (queryNot Z (1/2))`, `Z := mix agent (compl T)`. For `u` with `|u| ≥ |s|`:
   `prob Z u = (π(1|u) + 1 − t(u))/2` (`t = S.prob T`), so `π(1|u) < t(u) ⇒ prob Z u < 1/2 ⇒ prob C u = 1`, and
   `π(1|u) > t(u) ⇒ prob C u = 0`: `C` agrees with `targetOpp π t` at every non-tie history beyond `s`, and replays `s`.
2. Dominance: `S.dom C` gives `w > 0` with `w · historyMass (colKernel C) u ≤ evidence ζ u`. On target-free histories
   `u ⊒ s` (no tie at any strict prefix ⊒ s) consistent with the pure opponent `hardcodeOpp s (targetOpp π t)`,
   `historyMass (colKernel C) u = historyMass (pure opponent) u = 1` (colKernel_one/zero give the same 0/1 column law
   at every strict prefix — the tie case never occurs there), so `w ≤ evidence ζ u`.
3. Apply `moving_target` with `P := S.ζ`, `t := S.prob T` → hit `h` with `π(1|h) = t(h)` (ii).
4. Reward-consistency (i): `moving_target` does not state it, so either (a) choose `h` minimal: among all hits in the
   region pick one of minimal depth along the opponent's play; or (b) re-run the A2 argument (its proof works on the
   opponent's play tree: it argues by contradiction on the subtree of histories with `historyMass = 1` and no earlier
   hit). Practical route: prove the contrapositive — if no `h` in the region has BOTH `historyMass = 1` and a hit, then
   the dominance hypothesis of `moving_target` restricted to the consistent tree holds for a modified target
   `t'` (= `t` on the consistent tree, = a value `≠ π(1|·)` within `[ε+κ,1−ε−κ]` off it is NOT needed — off-tree histories
   have historyMass 0 and the A2 hypothesis only quantifies over `historyMass = 1` histories), and the hit it returns
   for `t'`… Simplest: copy the A2 proof (library file) and strengthen its conclusion to include `historyMass … h = 1`
   — inspect where its witness comes from.
5. Validity transfer: `Valid s` (stated with the const-0 tail) ⇒ `historyMass (hardcodeOpp s X) s = 1` for any tail `X`
   (hardcodeOpp only reads `s` on strict prefixes of `s`); TSAMP's proof has this lemma.
