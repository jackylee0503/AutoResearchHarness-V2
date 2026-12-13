import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.Module.Basic

namespace LiteralOracle
open Nat.Partrec

/-- A query `(T, x, p)`: machine code `T`, binary input `x`, rational threshold `p`. -/
abbrev Query : Type := Code × List Bool × ℚ

/-- One step of a probabilistic oracle machine: flip a fair coin, halt with an output bit, or
query the oracle. -/
inductive Node : Type
  | coin : Node
  | out : Bool → Node
  | query : Query → Node

/-- Node codes: `0` coin, `1` output `false`, `2` output `true`, `n + 3` query number `n`. -/
def decodeNode : ℕ → Option Node
  | 0 => some .coin
  | 1 => some (.out false)
  | 2 => some (.out true)
  | n + 3 => (Encodable.decode n : Option Query).map Node.query

/-- Machine semantics (finite alphabet, probabilistic, with oracle calls): on input `x`, after the
answers `σ` (coin results and oracle answers so far, oldest first), the machine `T` computes its next
node as the partial recursive function `T.eval` applied to the code of `(x, σ)`. Divergence of that
computation, or an ill-formed code, means the machine never halts from this point. Every
probabilistic oracle Turing machine is of this form and conversely. -/
noncomputable def nodeAt (T : Code) (x σ : List Bool) : Option Node := by
  classical
  exact if h : (T.eval (Encodable.encode (x, σ))).Dom then
    decodeNode ((T.eval (Encodable.encode (x, σ))).get h) else none

/-- Probability, under oracle `O`, of halting with output `b` within `n` nodes from position `σ`.
An oracle query `q` is answered `true` with probability `O q`. -/
noncomputable def hp (O : Query → ℝ) (T : Code) (x : List Bool) (b : Bool) :
    ℕ → List Bool → ℝ
  | 0, _ => 0
  | n + 1, σ =>
    match nodeAt T x σ with
    | Option.none => 0
    | some .coin => (hp O T x b n (σ ++ [false]) + hp O T x b n (σ ++ [true])) / 2
    | some (.out b') => if b' = b then 1 else 0
    | some (.query q) =>
        O q * hp O T x b n (σ ++ [true]) + (1 - O q) * hp O T x b n (σ ++ [false])

/-- `λ^O_T(b | x)`: probability that `T^O(x)` halts with output `b`. -/
noncomputable def outProb (O : Query → ℝ) (T : Code) (x : List Bool) (b : Bool) : ℝ :=
  ⨆ n : ℕ, hp O T x b n []

/-- Reflective oracle (Fallenstein–Taylor–Christiano 2015, the probabilistic-oracle-machine form
used by WHLT): answers are probabilities in `[0,1]`; if `T^O(x)` outputs `1` with probability
`> p` the query `(T,x,p)` is answered `1` surely; if it outputs `0` with probability `> 1 − p`
it is answered `0` surely. -/
def IsReflective (O : Query → ℝ) : Prop :=
  ∀ q : Query, 0 ≤ O q ∧ O q ≤ 1 ∧
    ((q.2.2 : ℝ) < outProb O q.1 q.2.1 true → O q = 1) ∧
    (1 - (q.2.2 : ℝ) < outProb O q.1 q.2.1 false → O q = 0)

/-- The Kakutani–Fan–Glicksberg fixed-point theorem (premise only; absent from pinned Mathlib). -/
def KFG : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (K : Set E), IsCompact K → Convex ℝ K → K.Nonempty →
    ∀ F : E → Set E, (∀ x ∈ K, (F x).Nonempty ∧ Convex ℝ (F x) ∧ F x ⊆ K) →
      IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ F p.1} →
      ∃ x ∈ K, x ∈ F x

end LiteralOracle

open LiteralOracle
open Nat.Partrec
/-- Step reflective oracle in the D3 form (WHLT Def 7/32, binary alphabet): for every `(T, x)` there
is a crossing point `q` with `λ^O_T(1|x) ≤ q ≤ 1 − λ^O_T(0|x)` such that queries below `q` are answered
`1` surely and queries above `q` are answered `0` surely (randomization only at `p = q`). -/
def IsStepReflective (O : Query → ℝ) : Prop :=
  (∀ q : Query, 0 ≤ O q ∧ O q ≤ 1) ∧
  ∀ (T : Code) (x : List Bool), ∃ c : ℝ,
    outProb O T x true ≤ c ∧ c ≤ 1 - outProb O T x false ∧
    ∀ p : ℚ, ((p : ℝ) < c → O (T, x, p) = 1) ∧ (c < p → O (T, x, p) = 0)

/-- `cross O T x c`: `c` is a crossing point of `(T, x)` (unique by S2C(i)); `c = λ̄^O_T(1|x)`. -/
def Cross (O : Query → ℝ) (T : Code) (x : List Bool) (c : ℝ) : Prop :=
  ∀ p : ℚ, ((p : ℝ) < c → O (T, x, p) = 1) ∧ (c < p → O (T, x, p) = 0)

/-- Prior weight of environment code `T`: `2^{-(encode T + 1)}` (sums to 1 over all codes). -/
noncomputable def w (T : Code) : ℝ := (1 / 2 : ℝ) ^ (Encodable.encode T + 1)

/-- Completed sequential probability of the binary percept string `h` under environment `T`, read
from completed one-step conditionals `cr T y = λ̄^O_T(1 | y)` along the prefixes of `h`. -/
noncomputable def chain (cr : Code → List Bool → ℝ) (T : Code) : List Bool → List Bool → ℝ
  | _, [] => 1
  | pre, b :: rest => (if b then cr T pre else 1 - cr T pre) * chain cr T (pre ++ [b]) rest

/-- `S2E` (Paper 3 continuation, S2 step 5: the universal mixture as ONE oracle machine). For every step
reflective oracle `O` and every completion `cr` (a crossing point for every `(T, y)`), there is a single
oracle machine `Q` that, on input a percept history `h`, halts almost surely and outputs the next percept
with exactly the Bayes posterior-predictive law of the universal mixture
`ζ^O = Σ_T 2^{-(encode T+1)} λ̄^O_T`:
`P(Q^O(h) = 1) = Σ_T w_T λ̄_T(h) λ̄_T(1|h) / Σ_T w_T λ̄_T(h)`, and the normaliser is positive. -/
def S2EStatement : Prop :=
  ∀ O : Query → ℝ, IsStepReflective O →
    ∀ cr : Code → List Bool → ℝ, (∀ T y, Cross O T y (cr T y)) →
      ∃ Q : Code, ∀ h : List Bool,
        0 < ∑' T : Code, w T * chain cr T [] h ∧
        outProb O Q h true =
          (∑' T : Code, w T * chain cr T [] h * cr T h) / ∑' T : Code, w T * chain cr T [] h ∧
        outProb O Q h false =
          (∑' T : Code, w T * chain cr T [] h * (1 - cr T h)) / ∑' T : Code, w T * chain cr T [] h

namespace S2ENV
/-- Sanity: the chain probability is the genuine product (one step), and the prior weights are positive. -/
theorem nv_chain_one (cr : Code → List Bool → ℝ) (T : Code) :
    chain cr T [] [true] = cr T [] := by simp [chain]
theorem nv_w_pos (T : Code) : 0 < w T := by unfold w; positivity
end S2ENV
