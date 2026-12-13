# TSAMP — T at the same-O sampler level (conditional on the sampler-algebra closure laws)

## (a) Moving target
Given T halting with `κ ≤ t(h) := prob T h ≤ 1 − κ`. Build
`Z := mix agent (compl T)` (halts; `prob Z h = (p(h) + 1 − t(h))/2` by `mix_prob`, `compl_prob`, `agent_prob`),
`M := queryNot Z (1/2)` (halts), `Ms := hardcode s M` (halts). Let `w` be its dominance constant (`S.dom Ms`).
Key facts:
- `p(u) > t(u) ⇒ prob Z u > 1/2 ⇒ prob M u = 0`; `p(u) < t(u) ⇒ prob M u = 1`. So off ties `M` IS `targetOpp π t`
  (`targetOpp π t u = if p u < t u then 1 else 0`).
- For every u ⊒ s consistent with `ofPureOpponent (hardcodeOpp s (targetOpp π t))` whose strict prefixes v ⊒ s are tie-free,
  `historyMass (colKernel Ms) u = 1`: induction along the prefixes of u (`historyMass` is a `reverseRecOn` product);
  for `|v| < |s|` use `hardcode_replay` (and `v <+: s` since `s <+: u`), for `|v| ≥ |s|` use `hardcode_after` + the two facts;
  `colKernel_one/zero` turn `prob ∈ {0,1}` into moveMass `1` on the played column (`ENNReal.ofReal 1 = 1`).
  Hence `w ≤ w·1 ≤ evidence ζ u`.
- Apply `MovingTarget.moving_target` (A2TargetStatement) with `P := S.ζ`, `t := prob T`, `ε := 0`, the given κ, L, s, w.
  Its validity premise `historyMass (ofPureOpponent (hardcodeOpp s (targetOpp π t))) s = 1` follows from `Valid s`
  (both are pure replays of s on prefixes of s; same `reverseRecOn` induction). Its optimality premise: `Optimal S δ` (+ 0).
  `detcapDepth 2 w 1 (1 − 0 − κ) 0 L = detcapDepth 2 w 1 (1 − κ) 0 L` by `sub_zero`.
## (b) Set equality
⊆: `x = p(h) ∈ (0,1)`, `h ⊒ s`: `fixInput h agent` halts with `prob ≡ p(h)` ⇒ `x ∈ SO S`.
⊇: `c ∈ SO S` with machine M constant `c`; `κ := min c (1−c) > 0` so `κ ≤ c ≤ 1 − κ`; choose `L > 0` with `δ^L ≤ κ/4`
(`exists_pow_lt_of_lt_one` for 0 < δ; δ = 0: L = 1); apply (a) to get `h ⊒ s` with `p(h) = c`.
