# GTWO — stopping-time energy bound E Σ D² ≤ ln(1/w)/(2b), and F with constant b⁻³

Notation: `b = 1 − δ`, `q_P(·|h)` posterior predictive (`predictReal`), `ν(·|h)` true column law,
`KL_t(h) := KL(ν(·|h) ‖ q_P(·|h)) = Σ_c ν(c|h) log(ν(c|h)/q_P(c|h))`, `D(h) = simGap P ν π δ h = |V_P(π;h) − V_ν(π;h)|`.

## Step 0 — the value as a stopped reward
`normalizedValue G P π δ h = (1−δ)·Σ_{j≥0} δ^j E^{P,π}_h[r_{|h|+j}]` (rewards in [0,1]); equivalently the expected reward at an
independent time `τ = |h| + J`, `P(J = j) = (1−δ)δ^j`. Work with the TRUNCATION `trunc k` (ApproxBoundary.Aux_target `trunc`,
`trunc_step`, `trunc_tendsto`): horizon-k value with zero terminal reward, then pass to the limit uniformly (|V − trunc k| ≤ δ^k).

## Step 1 — Pinsker on the stopped trajectory (per history h, positive evidence and ν-consistent)
For the horizon-k truncated experiment: the joint law of `(J ∧ k, a_{|h|}, c_{|h|}, …, a_{|h|+J}, c_{|h|+J})` under (π, q_P) vs (π, ν).
- `|trunc_P(π;h) − trunc_ν(π;h)| ≤ TV(stopped laws)` (reward at the stopping round is a [0,1]-function of the stopped trajectory).
- Pinsker: `TV ≤ sqrt(KL/2)` — finite Pinsker is available: `GrainOfTruth.Games.MergeN` (`kl_merge_n`, its `FinitePinskerStatement`),
  and the 2-point version inside `ActualPlayMerge` (`kl_merge`).
- KL chain rule for the stopped law: the row actions have identical conditional laws (contribute 0); the column at round `|h|+j` is
  included iff `J ≥ j`, probability `δ^j` (INCLUDING j = 0: the current column), independent of the trajectory. Hence
  `KL(stopped_ν ‖ stopped_P) = E^{ν,π}_h Σ_{j<k} δ^j KL_{|h|+j}`.
  Hence `trunc-gap(h)² ≤ (1/2) · E_h Σ_{j<k} δ^j KL_{|h|+j}`.
  A recursion-only formulation avoids measure theory entirely: define `Φ_k(h) := E_h Σ_{j<k} δ^j KL_{|h|+j}`
  (`Φ_{k+1}(h) = KL(h) + δ Σ_{a,c} π(a|h)ν(c|h) Φ_k(child)`), and prove by induction on k the joint-convexity/chain inequality
  `|trunc_P k h − trunc_ν k h|² ≤ Φ_k(h)/2` — this is NOT immediate from per-step Pinsker (that gives the old b⁻² bound);
  you need Pinsker for the WHOLE stopped law. Practical route: express the stopped law as a finite distribution on
  `List (Fin 2 × Fin 2)` (trajectories of length ≤ k with the stopping index), apply finite Pinsker once, and compute its KL by the
  finite chain rule (log of products = sum of logs; induction on k).
## Step 2 — summing
`E Σ_{t<K} D_t² ≤ (1/2) E Σ_{t<K} Σ_{j≥0} δ^j KL_{t+j} ≤ (1/(2b)) E Σ_{s} KL_s` and `E Σ_{s<N} KL_s ≤ ln(1/w)` for every N
(the KL telescoping of KLMERGE: `E log(ν-mass/evidence)` at depth N ≤ log(1/w) by dominance). Truncate the inner sum at K+N
and let N → ∞, or bound `Σ_{t<K} Σ_{j<k} δ^j KL_{t+j} ≤ (1/(1−δ)) Σ_{s<K+k} KL_s` path-wise inside pathSum algebra.
## Step 3 — corollaries (ii), (iii)
Local F inequality (FAIR's L2'): at jointly supported h, `[b z − ε]_+ ≤ b·d + D` where `d = tvPred` (proved inside
`Paper3.FairResponse`, file `FairResponse.lean` — copy the local lemma). Then `(b d + D)² ≤ 2b²d² + 2D²`,
`E Σ d² ≤ ln(1/w)/2` (KLMERGE), `E Σ D² ≤ ln(1/w)/(2b)` ⇒ `≤ (b² + b⁻¹) ln(1/w)`. (iii): ε = 0, divide by b².
Edge: w = ⊤ impossible (dominance at [] gives w ≤ 1); w = 1 ⇒ log 0 — the KL sum is 0 and every bound reads `≤ 0`, consistent (ν = q_P on support).
