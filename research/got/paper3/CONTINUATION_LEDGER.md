# Paper 3 continuation — claim ledger

Order: [CONTINUATION_ORDER.md](CONTINUATION_ORDER.md) (adopted 2026-12-13). Baseline: forced_mixing_preprint v0.1.
Statuses: PROVED_LEAN, PAPER_PROOF, CONDITIONAL, REFUTED, OPEN, BLOCKED. A weaker theorem leaves its parent OPEN.

## 0. Baseline pin (scheduler contract)

| item | value |
|---|---|
| Lean workspace | `~/dev/experiment-workspace/lean_proj` (git root = `experiment-workspace`) |
| baseline commit named by v0.1 | `009eff1` — **not reproducible from a clean checkout** (see R1) |
| repaired baseline commit | `5e743d4` (tracks `MetaGoTRegress.lean` + `Library/got-batch16..25`) |
| toolchain | `leanprover/lean4:v4.36.0` (Lean 4.36.0, commit 611c117b) |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| other deps | plausible 054b228c, LeanSearchClient 4fb58e74, importGraph 8370c640, proofwidgets 2f0f3520, aesop 66ff77cf, Qq ff055a2f, batteries b4b25a38, Cli 50810f72 |
| verification entry | `lean_proj/VerifyPaper3.lean` (18 `#print axioms`) |
| time indexing | round index = `h.length` (history of completed rounds, oldest first); root `[]` = round 0; `pathSum f k []` sums `f` over depths `0..k-1` |
| evidence | `G.evidence P h = Σ' i, P.weight i * G.historyMass (P.kernel i) h`; `historyMass` = product of column move masses, 0 on reward-inconsistent percepts |
| value | `normalizedValue = (1-δ) * ⨆ k, finiteValue k` with posterior predictive `predictReal = nextMass/evidence` |

### §8 declarations (exact Lean statements — printed 2026-12-13)
- `ActualPlayTie.A3TieStatement` (Thm 4.1): ∀ Index P ν π w δ ε, IsMeasureKernel ν → (∀ i, IsMeasureKernel (P.kernel i)) → DominatesKernelGame MP P ν w → ThresholdHalf π ν → 0 ≤ δ → δ < 1 → ε < (1-δ)/2 → EpsOptimalOnPathGame MP P δ ε π → ∀ k, pathSum MP ν π (NT.indicator 1) k [] ≤ log(1/w)((1-δ)²+(1-δ)⁻²)/((1-δ)/2-ε)².
- `ForcedMixing.A1ForceStatement` (Thm 3.2): global ε-optimality, valid prefix `s` for `hardcodeOpp s (thresholdOpp π t)`, tie-free dominance `w ≤ evidence P u` on the region of depth ≤ |s|+N ⇒ ∃ h ⊒ s, |h| < |s|+N, π(1|h) = t.
- `MovingTarget.A2TargetStatement` (Thm 3.3): same with `t : History → ℝ`, `t u ∈ [ε+κ, 1-ε-κ]`, `δ^L ≤ κ/4`.
- `OracleLayer.ThresholdSemantics π` (Def 6.1) — structure with fields ζ, ζ_measure, thr, thr_measure, thr_replay, thr_below, thr_above, wt, wt_pos, dom (all fields are HYPOTHESES when used).
- `OracleLayer.semantic_interface_consistent` (Prop 6.2): ∀ π, Nonempty (ThresholdSemantics π).
- `OracleConditional.oracle_conditional` (Thm 6.3) and `conditional_headlines` (`ReflectiveBridge δ ⇒ …`); `ReflectiveBridge δ := ∃ π S, GloballyOptimal S δ` — a Prop PARAMETER, not an axiom.
- `ActualPlaySharp.A3SharpStatement` (Thm 5.1).

Assumption kinds: no custom `axiom` anywhere (all 18 declarations: `[propext, Classical.choice, Quot.sound]`).
External content enters only as (i) hypotheses of the theorem statements, (ii) fields of `ThresholdSemantics`,
(iii) the Prop `ReflectiveBridge δ` passed as an argument. No typeclass carries mathematical content.

## 1. Claim ledger

| ID | claim | status | evidence | next |
|---|---|---|---|---|
| R1 | clean-clone build of VerifyPaper3 | **PASS at 5e743d4** (FAILED at 009eff1: `MetaGoTRegress.olean` missing, file untracked) | `checks/R_clean_build.log` | commit pin into paper |
| ENERGY | f ≤ b d + D ⇒ E Σ f² ≤ 2B(b²+b⁻²) | **PROVED_LEAN** (got-batch26, gate PASS all checks) | — | promote |
| E1 | ε=b/2, w=1 ⇒ p=½ at every jointly supported history; S_k = 0 | running `got-batch26` (EQ1 iii) | paper proof in EQ1/informal.md | — |
| E1+ | ε=b/2, any w ⇒ E Σ (p−½)² ≤ (1+b⁻⁴) ln(1/w) (new) | running (EQ1 ii) | — | — |
| TILT | ∀ε: E Σ_{NT} [b(½+|p−½|)−ε]_+² ≤ (b²+b⁻²) ln(1/w) | running (EQ1 i) | — | — |
| E2 | ε=b/2, any 0<w<1: infinitely many non-ties on every path, S_{e_j+1}=j+1 | running (EQ2) | exact-arith check `checks/check_e2_endpoint.py` (not proof) | — |
| F | ∀ε: E Σ [b z_r − ε]_+² ≤ (b²+b⁻²) ln(1/w); ε=0: E Σ (r−½)² ≤ (1+b⁻⁴) ln(1/w) | **PROVED_LEAN** (got-batch26 FAIR, gate PASS) | — | a.s. corollary via `Kernel.traj` |
| G1-bin | two players, MP: E Σ [b g − ε₁−ε₂]_+² ≤ 2(b²+b⁻²) ln(1/(w₁w₂)) | running `got-batch27` (MUTUAL2) | — | finite games |
| G3 | lower family b² min(k,N), w=4⁻ᴺ, global exact optimality ∀δ | running (LOWER) | — | — |
| KLMERGEN | finite Pinsker + merging for n columns | running `got-batch29` | — | feeds G1-fin, G2 |
| G1-fin | finite constant-sum games | OPEN (Lean class = RewardableZeroCounterGame; general games need value defs refactor) | — | after KLMERGEN |
| G2 | stopping-time constants b⁻¹ | OPEN | — | — |
| E+ | Ω(k/log k) non-tie count | OPEN | — | — |
| T | same-O sampler moving target | OPEN (paper work) | — | — |
| S1 | semantic joint existence | OPEN — Lean BLOCKED on Brouwer/Kakutani (absent from pinned Mathlib) | — | paper proof |
| S2 | literal oracle bridge | OPEN | — | — |
| R2 | per-headline independent audit | **DONE for baseline 11 headlines**: all statements MATCH; 15 prose over-claims | R2_STATEMENT_AUDIT.md | re-audit new headlines before release |
| R3 | two-component NV for 3.2/3.3 | OPEN (construction found, see §2) | — | Lean batch |
| R4 | Cor 3.4 in Lean | OPEN | — | Lean batch |
| Cor 4.2 | a.s. eventual ties | PAPER_PROOF (paper-only); Lean path measure available (`Mathlib/Probability/Kernel/IonescuTulcea/Traj.lean`) | — | attempt |
| B | oracle mismatch branch | OPEN | B0_CONTRACT.md v0.1 | freeze templates |

## 2. Working notes

### R3 two-component NV for Thm 3.2 (hand construction, to be formalized)
`w = 1/2`, `P = ½K₁ + ½K₂`, `K₁` = column 0 at round 0 then fair, `K₂` = column 1 at round 0 then fair; predictive is
fair at every positive-evidence history (root: ½/½; afterwards the surviving component is fair). Hence EVERY policy
is globally exactly optimal (ε = 0), any δ. Take `π ≡ t` and `s = [(a, ⟨0, u(a,0)⟩)]`: `K₁` replays `s`, so `C_t^s`
is dominated on the tie-free region `{s}` with `evidence(s) = ½ = w` — binding at the tested history `s`.
Conclusion `h = s`. A richer variant ties one round later (non-tie at `s`, fair predictive at `s` via equal
posterior weights). Global optimality is NOT an obstruction here because the predictive is fair everywhere.

### Open caveat from R2
A3 (Thm 4.1) NonVacuity is trivial (w=1, zero count). A w<1 instance with a genuinely positive count below the
boundary is still owed (EQ2 is AT the boundary).
