# PATHAS — path-measure corollaries (Cor 4.2 a.s., F a.s., E1+ a.s.)

Everything quantitative is already proved; this problem is the measure-theoretic bridge.

## Library results to invoke (exact statements are in the imported/packaged files; copy proofs if not importable)
- `GrainOfTruth.Games.ActualPlayTie.actual_play_tie` (A3, Thm 4.1): for `ε < b/2`, `∀ k, pathSum MP ν π (NT.indicator 1) k [] ≤ C`.
- FAIR (Paper3.FairResponse.fair_response, file `Library/GrainOfTruth/Games/FairResponse.lean`):
  (i) `∀ε ∀k, pathSum MP ν π (fun h => (max 0 (b*|ν(1|h) − 1/2| − ε))^2) k [] ≤ (b²+b⁻²) ln(1/w)`;
  (ii) `ε = 0 ⇒ pathSum ((ν(1|h) − 1/2)^2) ≤ (1+b⁻⁴) ln(1/w)`.
- EQ1 (Paper3.EqualityBoundary.equality_w_one, file `EqualityBoundary.lean`) (ii): `ε = b/2 ⇒ pathSum ((π(1|h) − 1/2)^2) ≤ (1+b⁻⁴) ln(1/w)`.
  These files live in `Library/GrainOfTruth/Games/` (namespaces `Paper3.*`); if importing them is not possible
  in the problem file, re-prove by importing and copying (they import only `ActualPlaySharp`).
- Here `ν = kernelOfPMF σ` (`moveMass h b = σ h b`); `IsMeasureKernel (kernelOfPMF σ)` from `PMF.tsum_coe`.

## Step 1 (bridge): expectation of finite path functionals = pathSum
For `f : History → ℝ` with `0 ≤ f` (and bounded on each depth — automatic: finitely many histories per depth that matter)
`∫⁻ ω, ENNReal.ofReal (Σ_{n<k} f (histOf ω n)) ∂(pathMeasure π σ) = ENNReal.ofReal (pathSum MP ν π f k [])`.
Route: `(pathMeasure).map (frestrictLe k)` is `partialTraj`-law of the first k+1 coordinates; by
`Kernel.traj_map_frestrictLe`, `partialTraj` unfolds as iterated `compProd` of `stepKernel`. Prove by induction on `k`
the stronger "from every finite prefix" form: for every `n` and `x : Π i : Iic n, Rd`,
`∫⁻ y, F(y) ∂(traj κ n x) = …` matching `pathSum f k (histFin n x)` (`lintegral_traj`, `traj_comp_partialTraj`,
`Kernel.partialTraj_succ_self` / `map_traj_succ_self`). The step uses `stepLaw = bind/map` and `PMF.toMeasure_apply_fintype`
to produce `Σ_a Σ_b π(a) σ(b) ·`, which is exactly the `pathSum` recursion with `finiteChild MP h a b = h ++ [(a, percept a b)]`.
Key identity: `histFin (n+1) (extend x r) = histFin n x ++ [(r.1, percept r.1 r.2)]` and `histOf ω n = histFin n (frestrictLe n ω)`.
Alternative cleaner route: define `G_k(ω) := Σ_{n<k} f (histOf ω n)` (depends on coordinates ≤ k) and use
`Kernel.lintegral_traj₀`/`integral_traj` for the one-step conditional expectation.

## Step 2 (monotone convergence)
`Σ_{n<k} f(histOf ω n)` increases in k; `lintegral_iSup` (or `lintegral_tsum`) gives
`∫⁻ Σ_n ofReal f(histOf ω n) ≤ ofReal C < ∞`, so `Σ_n f(histOf ω n) < ∞` a.e. (`ae_lt_top`).

## Step 3 (consequences)
(a) `f = NT.indicator 1`: finite sum of indicators ⇒ `{n | π(1|histOf ω n) ≠ 1/2}` finite (indicator series summable ⇔ finite support).
(b) `f = ([b z − ε]_+)^2`: summable squares ⇒ terms → 0 ⇒ `[b z − ε]_+ → 0` (`tendsto_atTop` of `Summable.tendsto_atTop_zero`, then sqrt / `abs` argument).
(c) `ε = 0`: `(σ(1|·) − 1/2)^2` summable ⇒ `σ(1|histOf ω n) → 1/2`. Note `(σ h 1).toReal = ((kernelOfPMF σ).moveMass h 1).toReal` by `rfl`.
(d) `ε = b/2`: EQ1 (ii) ⇒ `π(1|histOf ω n) → 1/2`.
The premise `ε < b/2` in (a) is needed only for A3; (b) holds for every ε (FAIR (i) has no ε restriction).
