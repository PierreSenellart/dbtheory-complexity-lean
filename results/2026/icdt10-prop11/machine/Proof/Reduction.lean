import Spec
import CslibFrontier.Computability.Complexity.Problems.Coloring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime

namespace Proof

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- The edges kept by the reduction: both endpoints declared and distinct. -/
def keepEdge (G : Graph) (e : ℕ × ℕ) : Bool :=
  decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) && decide (e.1 ≠ e.2)

/-- Renaming of an edge to positions in the list of distinct vertices. -/
def renameEdge (G : Graph) (e : ℕ × ℕ) : ℕ × ℕ :=
  (G.distinctVertices.idxOf e.1, G.distinctVertices.idxOf e.2)

/-- The reduction from 3-colorability to 2-orientability. -/
def reduce (G : Graph) : Problem.Instance :=
  ⟨G.distinctVertices.length, (G.edges.filter (keepEdge G)).map (renameEdge G)⟩

theorem computableInPolyTime_reduce : ComputableInPolyTime reduce encGraph Spec.enc := by
  have hkeep : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => keepEdge p.1 p.2)
      (encPair encGraph (encPair encNat encNat)) encBool := by
    unfold keepEdge
    fun_prop
  have hren : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => renameEdge p.1 p.2)
      (encPair encGraph (encPair encNat encNat)) (encPair encNat encNat) := by
    unfold renameEdge
    refine prod ?_ ?_
    · exact unary_to_binary.comp (idxOfWithInput (by fun_prop) (by fun_prop))
    · exact unary_to_binary.comp (idxOfWithInput (by fun_prop) (by fun_prop))
  unfold reduce
  exact Spec.enc_mk_polyTime (by fun_prop) (by fun_prop)

end Proof
