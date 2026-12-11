import Proof.Reduction

/-!
# The reduction is polynomial-time

The sorted fact list is produced by enumerating node pairs (`factList`), so the target encoding
`Spec.enc` of `reduce x` is the standard encoding of
`(factList G, k + 2m)` (or of the fixed no-instance), which `fun_prop` certifies.
-/

namespace Red

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Problem

theorem edgesE_polyTime :
    ComputableInPolyTime edgesE encGraph (encList (encPair encNat encNat)) := by
  unfold edgesE
  fun_prop

attribute [local fun_prop] edgesE_polyTime

theorem tl_polyTime : ComputableInPolyTime (fun p : Graph × ℕ => tl p.1 p.2)
    (encPair encGraph encUnary) encUnary := by
  unfold tl
  fun_prop

theorem hd_polyTime : ComputableInPolyTime (fun p : Graph × ℕ => hd p.1 p.2)
    (encPair encGraph encUnary) encUnary := by
  unfold hd
  fun_prop

attribute [local fun_prop] tl_polyTime hd_polyTime

theorem edgeFact_polyTime :
    ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ => edgeFact p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encBool := by
  unfold edgeFact
  fun_prop

attribute [local fun_prop] edgeFact_polyTime

theorem isFact_polyTime :
    ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => isFact p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) encUnary) encBool := by
  unfold isFact
  fun_prop

attribute [local fun_prop] isFact_polyTime

theorem factList_polyTime :
    ComputableInPolyTime factList encGraph (encList (encPair encNat encNat)) := by
  unfold factList numNodes
  fun_prop

attribute [local fun_prop] factList_polyTime

/-- The encoded data of `reduce x`, as computed. -/
def reduceData (x : VertexCoverInstance) : List (ℕ × ℕ) × ℕ :=
  if decide (x.k ≤ x.graph.vertices.toFinset.card) then
    (factList x.graph, x.k + 2 * (edgesE x.graph).length)
  else ([(0, 0)], 0)

theorem toData_reduce (x : VertexCoverInstance) : Spec.toData (reduce x) = reduceData x := by
  unfold reduce reduceData Spec.toData
  by_cases h : x.k ≤ x.graph.vertices.toFinset.card
  · simp [h, sortedFacts_dbG]
  · simp only [h, decide_false, ite_false, Bool.false_eq_true, Prod.mk.injEq, and_true]
    rw [Spec.sortedFacts, Finset.map_singleton, Finset.sort_singleton]
    rfl

theorem reduceData_polyTime :
    ComputableInPolyTime reduceData encVertexCoverInstance
      (encPair (encList (encPair encNat encNat)) encNat) := by
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.vertices.toFinset.card)
      encVertexCoverInstance encUnary := by
    simp_rw [← Graph.length_distinctVertices]
    exact (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  unfold reduceData
  exact ite' (binary_le' (by fun_prop) (unary_to_binary.comp hn)) (by fun_prop) (const _)

theorem reduce_polyTime : ComputableInPolyTime reduce encVertexCoverInstance Spec.enc :=
  reduceData_polyTime.of_enc_eq fun x => by
    change (encPair (encList (encPair encNat encNat)) encNat) (Spec.toData (reduce x)) = _
    rw [toData_reduce]

end Red
