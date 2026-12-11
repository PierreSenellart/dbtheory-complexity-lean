import Spec
import Proof.Defs
import Proof.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Tactic.PolyTime

open Turing.MultiTapeTM Cslib.Complexity Problem

namespace Proof

theorem nd_polyTime (i : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => nd p.2 i)
      (encPair (encPair encNat encNat) encUnary) encNat := by
  have hj : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
      (encPair (encPair encNat encNat) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  unfold nd
  fun_prop



abbrev GIn := (ℕ × ℕ) × ℕ
abbrev encGIn : GIn ↪ List Bool := encPair (encPair encNat encNat) encUnary

theorem fact_comp {p q : GIn → ℕ} (hp : ComputableInPolyTime p encGIn encNat)
    (hq : ComputableInPolyTime q encGIn encNat) (l : Letter) :
    ComputableInPolyTime (fun x => ((p x, l, q x) : Fact)) encGIn Spec.encFact :=
  hp.prod ((ComputableInPolyTime.const l).prod hq)

theorem su_polyTime : ComputableInPolyTime (fun p : GIn => 32 * p.1.1) encGIn encNat := by
  fun_prop
theorem tu_polyTime : ComputableInPolyTime (fun p : GIn => 32 * p.1.1 + 1) encGIn encNat := by
  fun_prop
theorem sv_polyTime : ComputableInPolyTime (fun p : GIn => 32 * p.1.2) encGIn encNat := by
  fun_prop
theorem tv_polyTime : ComputableInPolyTime (fun p : GIn => 32 * p.1.2 + 1) encGIn encNat := by
  fun_prop


theorem gadget_polyTime :
    ComputableInPolyTime (fun p : GIn => gadget p.1.1 p.1.2 p.2) encGIn (encList Spec.encFact) :=
  (ComputableInPolyTime.cons' (fact_comp su_polyTime tu_polyTime Letter.a)
    (ComputableInPolyTime.cons' (fact_comp sv_polyTime tv_polyTime Letter.a)
    (ComputableInPolyTime.cons' (fact_comp tu_polyTime (nd_polyTime 1) Letter.x)
    (ComputableInPolyTime.cons' (fact_comp (nd_polyTime 1) (nd_polyTime 2) Letter.b)
    (ComputableInPolyTime.cons' (fact_comp (nd_polyTime 1) (nd_polyTime 3) Letter.d)
    (ComputableInPolyTime.cons' (fact_comp (nd_polyTime 5) (nd_polyTime 4) Letter.a)
    (ComputableInPolyTime.cons' (fact_comp (nd_polyTime 6) (nd_polyTime 4) Letter.c)
    (ComputableInPolyTime.cons' (fact_comp (nd_polyTime 4) (nd_polyTime 1) Letter.x)
    (ComputableInPolyTime.cons' (fact_comp (nd_polyTime 7) (nd_polyTime 1) Letter.x)
    (ComputableInPolyTime.cons' (fact_comp (nd_polyTime 8) (nd_polyTime 7) Letter.c)
    (ComputableInPolyTime.cons' (fact_comp (nd_polyTime 7) (nd_polyTime 9) Letter.x)
    (ComputableInPolyTime.cons' (fact_comp (nd_polyTime 9) (nd_polyTime 11) Letter.b)
    (ComputableInPolyTime.cons' (fact_comp (nd_polyTime 9) (nd_polyTime 10) Letter.d)
    (ComputableInPolyTime.cons' (fact_comp (nd_polyTime 12) (nd_polyTime 9) Letter.x)
    (ComputableInPolyTime.cons' (fact_comp (nd_polyTime 13) (nd_polyTime 12) Letter.a)
    (ComputableInPolyTime.cons' (fact_comp (nd_polyTime 14) (nd_polyTime 12) Letter.c)
    (ComputableInPolyTime.cons' (fact_comp (nd_polyTime 12) (nd_polyTime 15) Letter.x)
    (ComputableInPolyTime.cons' (fact_comp (nd_polyTime 15) (nd_polyTime 16) Letter.b)
    (ComputableInPolyTime.cons' (fact_comp tv_polyTime (nd_polyTime 15) Letter.x)
    (ComputableInPolyTime.const []))))))))))))))))))))

theorem goodEdges_polyTime :
    ComputableInPolyTime (fun x : VertexCoverInstance => goodEdges x.graph)
      encVertexCoverInstance (encList (encPair encNat encNat)) := by
  unfold goodEdges
  fun_prop

theorem gadgetFacts_polyTime :
    ComputableInPolyTime (fun x : VertexCoverInstance => gadgetFacts x.graph)
      encVertexCoverInstance (encList Spec.encFact) := by
  unfold gadgetFacts
  exact ComputableInPolyTime.flatMapWithInput
    ((ComputableInPolyTime.zipIdx _).comp goodEdges_polyTime)
    (gadget_polyTime.comp (ComputableInPolyTime.snd _ _))

theorem encFact_polyTime :
    ComputableInPolyTime (fun f : Fact => Spec.encFact f) Spec.encFact encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem gadgetWords_polyTime :
    ComputableInPolyTime
      (fun x : VertexCoverInstance => sortWords ((gadgetFacts x.graph).map Spec.encFact))
      encVertexCoverInstance (encList encBits) := by
  refine sortWords_polyTime.comp ?_
  exact ComputableInPolyTime.mapWithInput gadgetFacts_polyTime
    (encFact_polyTime.comp (ComputableInPolyTime.snd _ _))

theorem thr_polyTime :
    ComputableInPolyTime (fun x : VertexCoverInstance => x.k + 4 * (goodEdges x.graph).length)
      encVertexCoverInstance encNat := by
  have hm : ComputableInPolyTime (fun x : VertexCoverInstance => (goodEdges x.graph).length)
      encVertexCoverInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list _).comp goodEdges_polyTime)
  fun_prop

theorem card_polyTime :
    ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.vertices.toFinset.card)
      encVertexCoverInstance encUnary := by
  simp_rw [← Graph.length_distinctVertices]
  exact (ComputableInPolyTime.length_list encNat).comp
    (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))

/-- The encoded output, as a pair of the sorted fact words and the threshold. -/
def reduceWords (x : VertexCoverInstance) : List (List Bool) × ℕ :=
  if decide (x.k ≤ x.graph.vertices.toFinset.card) then
    (sortWords ((gadgetFacts x.graph).map Spec.encFact), x.k + 4 * (goodEdges x.graph).length)
  else (sortWords (badFacts.map Spec.encFact), 0)

theorem reduceWords_polyTime :
    ComputableInPolyTime reduceWords encVertexCoverInstance (encPair (encList encBits) encNat) := by
  unfold reduceWords
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.binary_le' (by fun_prop)
      (ComputableInPolyTime.unary_to_binary.comp card_polyTime))
    (gadgetWords_polyTime.prod thr_polyTime) (ComputableInPolyTime.const _)

theorem enc_mk (l : List Fact) (K : ℕ) :
    Spec.enc ⟨l.toFinset, K⟩ =
      encPair (encList encBits) encNat (sortWords (l.map Spec.encFact), K) := by
  rw [sortWords_eq]
  have h : (l.map Spec.encFact).toFinset = l.toFinset.map Spec.encFact := by
    ext w; simp
  rw [h]
  rfl

theorem reduce_polyTime :
    ComputableInPolyTime reduce encVertexCoverInstance Spec.enc := by
  refine reduceWords_polyTime.of_enc_eq fun x => ?_
  unfold reduce reduceWords outFacts outK
  by_cases h : x.k ≤ x.graph.vertices.toFinset.card
  · simp only [h, ↓reduceIte, decide_true]
    exact enc_mk _ _
  · simp only [h, ↓reduceIte, decide_false]
    exact enc_mk _ _

end Proof
