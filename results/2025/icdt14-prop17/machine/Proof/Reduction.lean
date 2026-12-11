import Spec
import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# NP-hardness: reduction from exact cover by 3-sets

Following Case 1 of the proof of Proposition 16 of the full version (Proposition 17 of the
published paper): from an X3C instance, the metric has a point for every element and every set,
an element is at distance 1 from the sets containing it (here all other distances between
distinct points are 2, a metric), Γ = {(0), (3)} at every point, one cell per element, τ = 1.

Elements are arbitrary naturals, so an element is represented by the position of its first
occurrence in the flattened list of sets; the points are the positions `0, …, L - 1` of the
flattened list (`L` its length) followed by the sets `L, …, L + m - 1`.
-/

open Turing.MultiTapeTM Cslib.Complexity
open scoped Spec

namespace Proof

/-- The identity on naturals, used to mark a unary-to-binary conversion for `fun_prop`. -/
def ub (n : ℕ) : ℕ := n

@[simp] theorem ub_eq (n : ℕ) : ub n = n := rfl

@[fun_prop] theorem ub_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => ub (f x)) encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp hf

namespace Red

/-- A set of three distinct elements. -/
def triple (S : List ℕ) : Bool :=
  decide (S.length = 3) && (S.getD 0 0 != S.getD 1 0) && (S.getD 0 0 != S.getD 2 0) &&
    (S.getD 1 0 != S.getD 2 0)

/-- The occurrence position `x` lies in the set `y` (a point `≥ L`). -/
def adj (C : List (List ℕ)) (x y : ℕ) : Bool :=
  decide (x < C.flatten.length) && decide (C.flatten.length ≤ y) &&
    decide (C.flatten.getD x 0 ∈ C.getD (y - C.flatten.length) [])

/-- The distance of the reduced metric. -/
def distQ (C : List (List ℕ)) (x y : ℕ) : ℚ :=
  if x = y then 0 else if (adj C x y || adj C y x) = true then 1 else 2

/-- The positions of first occurrences of elements in the flattened list. -/
def firsts (C : List (List ℕ)) : List ℕ :=
  (List.range C.flatten.length).filter
    fun t => decide (C.flatten.getD t 0 ∉ C.flatten.take t)

/-- The instance built from a nonempty list of triples. -/
def main (C : List (List ℕ)) : Problem.Instance where
  numAttrs := 1
  numPoints := C.flatten.length + C.length
  dist := (List.range (C.flatten.length + C.length)).map fun x =>
    (List.range (C.flatten.length + C.length)).map fun y => distQ C x y
  constraint := List.replicate (C.flatten.length + C.length) [[0], [3]]
  cells := (firsts C).map fun t => (0, ub t)
  threshold := 1

/-- A fixed yes-instance. -/
def yesInst : Problem.Instance where
  numAttrs := 1
  numPoints := 2
  dist := [[0, 1], [1, 0]]
  constraint := [[[0]], [[1]]]
  cells := [(0, 0)]
  threshold := 1

/-- A fixed no-instance (threshold `0`). -/
def noInst : Problem.Instance where
  numAttrs := 0
  numPoints := 0
  dist := []
  constraint := []
  cells := []
  threshold := 0

/-- The reduction. -/
def reduce (C : List (List ℕ)) : Problem.Instance :=
  if C.all triple then (if C.isEmpty then yesInst else main C) else noInst

theorem triple_polyTime : ComputableInPolyTime triple (encList encNat) encBool := by
  unfold triple; fun_prop

attribute [local fun_prop] triple_polyTime

theorem reduce_polyTime : ComputableInPolyTime reduce encNatSetList Spec.enc := by
  unfold reduce main distQ adj firsts yesInst noInst
  fun_prop

end Red
end Proof
