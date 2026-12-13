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


/-- `D` is closed under static query-dependence: any machine having (on some input, at some position) a
query node about a machine of `D` belongs to `D`. -/
def QueryClosed (D : Set Code) : Prop :=
  ∀ M : Code, (∃ (x σ : List Bool) (q : Query), nodeAt M x σ = some (Node.query q) ∧ q.1 ∈ D) → M ∈ D

/-- `BL` (Paper 3 continuation, B branch, local modification lemma B-L). Assuming KFG: let `O` be a step
reflective oracle, `T*` a machine that never halts under any oracle (every node computation fails), and `D`
a query-closed set of machines containing `T*`. For every `c ∈ [0,1]` there is a step reflective oracle `O'`
whose crossing point at every `(T*, x)` is `c` and which AGREES with `O` on every query about a machine
outside `D`. -/
def BLStatement : Prop :=
  KFG → ∀ (O : Query → ℝ), IsStepReflective O →
    ∀ (Tstar : Code), (∀ x σ, nodeAt Tstar x σ = Option.none) →
    ∀ (D : Set Code), Tstar ∈ D → QueryClosed D →
    ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      ∃ O' : Query → ℝ, IsStepReflective O' ∧
        (∀ (x : List Bool) (p : ℚ), ((p : ℝ) < c → O' (Tstar, x, p) = 1) ∧ (c < p → O' (Tstar, x, p) = 0)) ∧
        ∀ q : Query, q.1 ∉ D → O' q = O q

namespace BLNV
/-- Sanity: the universe of codes is query-closed (so `D` exists), and depth-0 semantics is genuine. -/
theorem nv_univ_closed : QueryClosed Set.univ := fun _ _ => Set.mem_univ _
theorem nv_depth_zero (O : Query → ℝ) (S : Code) (x : List Bool) : hp O S x true 0 [] = 0 := rfl
end BLNV
