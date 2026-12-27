import Return34
import Stitch35
namespace Sophie.Result35
open Erdos64.Expander.Prune07 Erdos64.Expander.Passage13 Erdos64.Expander.Return30
open Erdos64.Expander.Return31 Erdos64.Expander.Return32 Sophie.Aggregate31
variable {V : Type} [DecidableEq V]

theorem ladder : Ladder V := Sophie.Transfer34.ladder (Sophie.Stitch35.stitch V)

theorem manyPairs : SequenceInput V :=
  Erdos64.Expander.Return34.manyPairs (Sophie.Stitch35.stitch V)

theorem hamiltonian :
    ∃ C : Nat, 0<C ∧ ∀ (X : List V) (E : Edges V) (T : List (List V)),
      CubicHost X E → SpanningCycle X E → Triangles E T →
      C * X.length ≤ T.length^3 → Power E :=
  Erdos64.Expander.Return34.hamiltonian (Sophie.Stitch35.stitch V)

theorem near :
    ∃ d : Nat, 1≤d ∧ ∀ (X : List V) (E : Edges V) (x y : V) (P U : List V)
      (T : List (List V)), CubicHost X E → Way E x y P → Adj E y x →
      X.Perm (P++U) → 3≤P.length → Triangles E T →
      72057594037927936*U.length ≤ P.length → d*(U.length+4) ≤ X.length →
      trianglePrice d * X.length ≤ (T.length-U.length)^3 → Power E :=
  Erdos64.Expander.Return34.near (Sophie.Stitch35.stitch V)

theorem numbered : ∃ C : Nat, 0<C ∧ ∀ (X : List Nat) (E : Edges Nat) (T : List (List Nat)),
    CubicHost X E → SpanningCycle X E → Triangles E T →
    C * X.length ≤ T.length^3 → Power E := hamiltonian

end Sophie.Result35
