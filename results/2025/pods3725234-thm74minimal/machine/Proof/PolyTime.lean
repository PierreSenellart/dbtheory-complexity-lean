import Proof.Defs
import Proof.Sort
import CslibFrontier.Tactic.PolyTime

/-!
# The reduction is polynomial-time
-/

open Turing.MultiTapeTM Cslib.Complexity ComputableInPolyTime

namespace Proof

theorem nV_polyTime : ComputableInPolyTime nV encVertexCoverInstance encUnary := by
  unfold nV; fun_prop

theorem lam_polyTime : ComputableInPolyTime lam encVertexCoverInstance encUnary :=
  bitsBoundedBinaryValueWithInput nV_polyTime
      (bitsReverse.comp (encoding_comp (by fun_prop)))

theorem nT_polyTime : ComputableInPolyTime nT encVertexCoverInstance encUnary := by
  unfold nT
  exact unary_mul' (const 3) (unary_add' nV_polyTime (const 2))

theorem nI_polyTime : ComputableInPolyTime nI encVertexCoverInstance encUnary := by
  unfold nI
  exact unary_add' (unary_mul' (const 2) lam_polyTime) (const 2)

theorem nP_polyTime : ComputableInPolyTime nP encVertexCoverInstance encUnary := by
  unfold nP
  exact unary_add' (unary_add' nV_polyTime nT_polyTime) nI_polyTime

attribute [local fun_prop] nV_polyTime lam_polyTime nT_polyTime nI_polyTime nP_polyTime

theorem triPairs_polyTime : ComputableInPolyTime triPairs encVertexCoverInstance
    (encList (encPair encUnary encUnary)) := by
  unfold triPairs
  have hn : ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => nV p.1)
      (encPair encVertexCoverInstance encUnary) encUnary := nV_polyTime.comp (fst _ _)
  have hi : ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => 3 * p.2)
      (encPair encVertexCoverInstance encUnary) encUnary := unary_mul' (const 3) (snd _ _)
  have ha := unary_add' hn hi
  have hb := unary_add' ha (const 1)
  have hc := unary_add' ha (const 2)
  exact flatMapWithInput (range.comp (unary_add' nV_polyTime (const 2)))
    ((cons _).comp ((ha.prod hb).prod ((cons _).comp ((hb.prod hc).prod
      ((cons _).comp ((ha.prod hc).prod (const [])))))))

attribute [local fun_prop] triPairs_polyTime

theorem gVecs_polyTime : ComputableInPolyTime gVecs encVertexCoverInstance
    (encList (encList encBool)) := by
  unfold gVecs goodEdge; fun_prop

theorem triVecs_polyTime : ComputableInPolyTime triVecs encVertexCoverInstance
    (encList (encList encBool)) := by
  unfold triVecs pairVec; fun_prop

attribute [local fun_prop] gVecs_polyTime triVecs_polyTime

theorem posList_polyTime (c : ℕ) : ComputableInPolyTime (posList c) encVertexCoverInstance
    (encList (encList encBool)) := by
  unfold posList coreVecs kVec; fun_prop

theorem negList_polyTime (c : ℕ) : ComputableInPolyTime (negList c) encVertexCoverInstance
    (encList (encList encBool)) := by
  unfold negList
  have h1 : ComputableInPolyTime (fun x => List.replicate (nP x + c + 2) false)
      encVertexCoverInstance (encList encBool) :=
    replicate (unary_add' (unary_add' nP_polyTime (const c)) (const 2)) (const false)
  have h2 : ComputableInPolyTime (fun x => List.replicate (nP x) true ++ List.replicate (c + 2) false)
      encVertexCoverInstance (encList encBool) :=
    listAppend' (replicate nP_polyTime (const true)) (const _)
  have h3 : ComputableInPolyTime (fun x => (List.range (c - 1)).map fun h =>
      List.replicate (nP x) true ++ kVec c (h + 1) ++ [false])
      encVertexCoverInstance (encList (encList encBool)) :=
    mapConst _ fun h _ => listAppend' (listAppend' (replicate nP_polyTime (const true)) (const _))
      (const _)
  exact (cons _).comp (h1.prod ((cons _).comp (h2.prod h3)))

theorem xVec_polyTime (c : ℕ) : ComputableInPolyTime (xVec c) encVertexCoverInstance
    (encList encBool) := by
  unfold xVec
  exact listAppend' (replicate (unary_add' (unary_add' nP_polyTime (const c)) (const 1))
    (const false)) (const [true])

/-- Converting a list of framed Boolean lists to a list of raw bit strings. -/
theorem toBitsList {γ : Type} {enc : γ ↪ List Bool} {f : γ → List (List Bool)}
    (hf : ComputableInPolyTime f enc (encList (encList encBool))) :
    ComputableInPolyTime f enc (encList encBits) := by
  have h := mapWithInput (f := fun _ (y : List Bool) => y) hf
    ((bits_encList_polyTime encBool).2.comp (snd enc (encList encBool)))
  simpa only [List.map_id'] using h

/-- The canonical tuple of the constructed instance, computed directly. -/
def tuple (c : ℕ) (x : VertexCoverInstance) :
    List (List Bool) × List (List Bool) × List Bool × List ℕ :=
  (sortLex (posList c x), sortLex (negList c x), xVec c x, [nP x + c + 1])

theorem tuple_polyTime (c : ℕ) : ComputableInPolyTime (tuple c) encVertexCoverInstance
    (encPair (encList encBits) (encPair (encList encBits) (encPair encBits (encList encNat)))) := by
  unfold tuple
  refine (sortLex_polyTime.comp (toBitsList (posList_polyTime c))).prod
    ((sortLex_polyTime.comp (toBitsList (negList_polyTime c))).prod
      (((bits_encList_polyTime encBool).2.comp (xVec_polyTime c)).prod ?_))
  exact (cons encNat).comp ((unary_to_binary.comp
    (unary_add' (unary_add' nP_polyTime (const c)) (const 1))).prod (const []))

theorem enc_inst (c : ℕ) (x : VertexCoverInstance) :
    Spec.enc (inst c x) = Spec.encTuple (tuple c x) := by
  simp only [Spec.enc, Function.Embedding.coeFn_mk, Spec.toTuple, inst, tuple, sortLex_eq,
    Finset.sort_singleton]

theorem inst_polyTime (c : ℕ) :
    ComputableInPolyTime (inst c) encVertexCoverInstance Spec.enc :=
  (tuple_polyTime c).of_enc_eq fun x => enc_inst c x

theorem guard_polyTime : ComputableInPolyTime guard encVertexCoverInstance encBool := by
  unfold guard
  exact (unary_to_binary.comp lam_polyTime).decide_eq' (by fun_prop)

end Proof
