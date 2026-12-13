# S2 — literal oracle bridge: staged plan (2026-12-13)

Order text (§S2): track actual finite-alphabet probabilistic machine semantics, reflectivity, completion, estimability,
sampling, dominant ζ, policy compilation and Bellman optimality in separate declarations; single-component prior with
kernel ζ; a reformulated structure containing the desired existential conclusion is a failure; if incomplete, report S1 at
its true level and S2 as conditional.

Design rule: every stage is a theorem about the CONCRETE machine model below; the only premise allowed is a named textbook
theorem absent from Mathlib (KFG). No structure fields carry conclusions.

## Machine model (fixed in S2A, `LiteralOracle` namespace)
`Nat.Partrec.Code` programs; on input `x : List Bool`, after answers `σ : List Bool`, the next node is
`decodeNode (T.eval ⟨x, σ⟩)` ∈ {coin, out b, query (T', x', p)}; divergence = never halts.
`hp O T x b n σ` (depth-n halting probability), `outProb O T x b = ⨆ n hp …` (= λ^O_T(b|x)).
This model is Turing-complete for probabilistic oracle machines (every node function is partial recursive and conversely).

## Stages
| stage | declaration(s) | content | status |
|---|---|---|---|
| S2A | `outProb`, `IsReflective`; `S2AStatement` | semantic sanity (λ ∈ [0,1], defective) + KFG ⇒ ∃ reflective oracle (FTC 2015) | statement typechecked; queued |
| S2B | `IsStep`; step existence | WHLT Def 7/32 step oracles exist (crossing point per (T,x)); proof route to be checked against WHLT App C — a convex combination of step functions is not step, so the KFG space must be parametrized differently | OPEN (route unchecked) |
| S2C | `completion` λ̄ | λ̄^O_T(1|x) := λ1/(λ0+λ1) or the WHLT completion; C3: proper (a.s.-halting) machines have λ̄ = λ | OPEN |
| S2D | estimability, sampling | an O-machine that samples from λ̄^O_T(·|x) (query-bisection), halting a.s.; estimability of Γ_t for computable δ | OPEN |
| S2E | dominant ζ | universal mixture ζ^O = Σ_T 2^{-ℓ(T)} λ̄^O_T as ONE kernel in column coordinates (single-component prior); dominance ζ ≥ 2^{-ℓ(T)} λ̄_T for proper T. Dominance does not identify posterior ratios. | OPEN |
| S2F | policy compilation | the same-O agent machine T_π (WHLT Thm 18 construction) and π(·|h) := its output law; D11 at zero-mass histories | OPEN |
| S2G | Bellman optimality | T_π is globally exactly optimal under ζ^O (Thm 18), for the fixed computable δ the machine uses; abstract lemmas keep arbitrary real δ | OPEN |
| S2H | literal bridge | from S2A–S2G: `LB(δ)` := ∃ O reflective, (π_O, S_O) with S_O : ThresholdSemantics π_O built from machine kernels (threshold machines `M_t^s`), GloballyOptimal; then `conditional_headlines` read literally | OPEN |

Dependencies: S2A → S2B → S2C → {S2D, S2E} → S2F → S2G → S2H. S1KFG (semantic) is independent and gives `SB(δ)`.

Honest status line for the paper until S2H is done: "the oracle-specific reading of the headlines is CONDITIONAL on the
literal bridge LB(δ), whose machine-level components S2A–S2G are cited from WHLT v1 (pinned) and partially formalized
(list the stages that are PROVED_LEAN)."
