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

/-- `S2A` (Paper 3 continuation, target S2 step 1: machine semantics + reflectivity). Assuming only
the KFG fixed-point theorem, a reflective oracle exists for the concrete class of ALL probabilistic
oracle machines (`Nat.Partrec.Code` semantics above). Statement also records the two basic semantic
facts the bridge uses: output probabilities lie in `[0,1]` and are defective (`λ(0)+λ(1) ≤ 1`)
for every oracle with values in `[0,1]`. -/
def S2AStatement : Prop :=
  (∀ (O : Query → ℝ), (∀ q, 0 ≤ O q ∧ O q ≤ 1) → ∀ (T : Code) (x : List Bool),
    0 ≤ outProb O T x false ∧ 0 ≤ outProb O T x true ∧
    outProb O T x false + outProb O T x true ≤ 1) ∧
  (KFG → ∃ O : Query → ℝ, IsReflective O)

theorem target : S2AStatement := sorry
