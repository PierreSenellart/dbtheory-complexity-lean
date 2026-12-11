import Proof.Reduction
import Proof.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

namespace ProofCore

local notation "encVC" => encVertexCoverInstance

theorem pt_n : ComputableInPolyTime (fun x : VertexCoverInstance =>
    x.graph.distinctVertices.length) encVC encUnary := by
  fun_prop

theorem pt_kc : ComputableInPolyTime (fun x : VertexCoverInstance =>
    min x.k x.graph.distinctVertices.length) encVC encUnary := by
  have h := bitsBoundedBinaryValueWithInput pt_n
    (bitsReverse.comp (encoding_comp (by fun_prop : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.k) encVC encNat)))
  convert h using 2 with x
  simp only [Function.comp_apply, encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits]
  omega

theorem pt_yo {γ : Type} {enc : γ ↪ List Bool} {V : γ → List ℕ} {r u v : γ → ℕ}
    (hV : ComputableInPolyTime V enc (encList encNat)) (hr : ComputableInPolyTime r enc encUnary)
    (hu : ComputableInPolyTime u enc encNat) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => yo (V x) (r x) (u x) (v x)) enc encBits := by
  unfold yo
  fun_prop

theorem pt_yf {γ : Type} {enc : γ ↪ List Bool} {V : γ → List ℕ} {r u f : γ → ℕ}
    (hV : ComputableInPolyTime V enc (encList encNat)) (hr : ComputableInPolyTime r enc encUnary)
    (hu : ComputableInPolyTime u enc encNat) (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x => yf (V x) (r x) (u x) (f x)) enc encBits := by
  unfold yf
  fun_prop

theorem pt_yOrig {r : VertexCoverInstance → ℕ} (hr : ComputableInPolyTime r encVC encUnary) :
    ComputableInPolyTime (fun x => yOrig x.graph (r x)) encVC (encList encBits) := by
  unfold yOrig
  apply flatMapWithInput (by fun_prop)
  apply mapWithInput
  · apply filterWithInput (by fun_prop)
    fun_prop
  · apply pt_yo <;> fun_prop

theorem pt_yFresh {r : VertexCoverInstance → ℕ} (hr : ComputableInPolyTime r encVC encUnary) :
    ComputableInPolyTime (fun x => yFresh x.graph (r x)) encVC (encList encBits) := by
  unfold yFresh
  apply flatMapWithInput (by fun_prop)
  apply mapWithInput
  · exact unary_range' (hr.comp (fst _ _))
  · apply pt_yf <;> fun_prop

theorem pt_yAll {r : VertexCoverInstance → ℕ} (hr : ComputableInPolyTime r encVC encUnary) :
    ComputableInPolyTime (fun x => yAll x.graph (r x)) encVC (encList encBits) := by
  unfold yAll
  exact (listAppend encBits).comp ((pt_yOrig hr).prod (pt_yFresh hr))

theorem pt_negList (h : ℕ) {Y : VertexCoverInstance → List (List Bool)}
    {L : VertexCoverInstance → ℕ} (hY : ComputableInPolyTime Y encVC (encList encBits))
    (hL : ComputableInPolyTime L encVC encUnary) :
    ComputableInPolyTime (fun x => negList (Y x) h (L x)) encVC (encList encBits) := by
  unfold negList
  apply flatMapWithInput hY
  apply mapConst
  intro b _
  fun_prop

theorem pt_posList (h : ℕ) {N L : VertexCoverInstance → ℕ}
    (hN : ComputableInPolyTime N encVC encUnary) (hL : ComputableInPolyTime L encVC encUnary) :
    ComputableInPolyTime (fun x => posList (N x) h (L x)) encVC (encList encBits) := by
  unfold posList
  have h1 : ComputableInPolyTime (fun x => List.replicate (N x) false ++ unitVec h 0 ++
      List.replicate (L x) true) encVC encBits := by fun_prop
  have h2 : ComputableInPolyTime (fun x => (List.range' 1 (h - 1)).map fun i =>
      List.replicate (N x) true ++ unitVec h i ++ List.replicate (L x) false) encVC
      (encList encBits) := mapConst _ (fun i _ => by fun_prop)
  exact (cons encBits).comp (h1.prod h2)

/-- The tuple `Spec.toTuple (reduce q x)`, computed with sorting by insertion. -/
def reduceTuple (q : Problem.Param) (x : VertexCoverInstance) :
    List (List Bool) × List (List Bool) × List Bool × List ℕ :=
  if decide (min x.k x.graph.distinctVertices.length = x.k) then
    (if decide (x.graph.distinctVertices.length < min x.k x.graph.distinctVertices.length + 2)
      then Spec.toTuple noInst
    else if decide (min x.k x.graph.distinctVertices.length = 0) then
      (if hasEdge x.graph then Spec.toTuple (yesInst q.1) else Spec.toTuple noInst)
    else
      (ProofSort.sortDedup (posList (x.graph.distinctVertices.length +
          (x.graph.distinctVertices.length - 2 * min x.k x.graph.distinctVertices.length))
        (hOf q) (2 * (min x.k x.graph.distinctVertices.length +
          (x.graph.distinctVertices.length - 2 * min x.k x.graph.distinctVertices.length)) -
          (x.graph.distinctVertices.length +
          (x.graph.distinctVertices.length - 2 * min x.k x.graph.distinctVertices.length)))),
       ProofSort.sortDedup (negList (yAll x.graph (x.graph.distinctVertices.length -
          2 * min x.k x.graph.distinctVertices.length))
        (hOf q) (2 * (min x.k x.graph.distinctVertices.length +
          (x.graph.distinctVertices.length - 2 * min x.k x.graph.distinctVertices.length)) -
          (x.graph.distinctVertices.length +
          (x.graph.distinctVertices.length - 2 * min x.k x.graph.distinctVertices.length)))),
       List.replicate (x.graph.distinctVertices.length +
          (x.graph.distinctVertices.length - 2 * min x.k x.graph.distinctVertices.length) + hOf q +
          (2 * (min x.k x.graph.distinctVertices.length +
          (x.graph.distinctVertices.length - 2 * min x.k x.graph.distinctVertices.length)) -
          (x.graph.distinctVertices.length +
          (x.graph.distinctVertices.length - 2 * min x.k x.graph.distinctVertices.length)))) false,
       []))
  else Spec.toTuple (yesInst q.1)

theorem toTuple_mainInst (Y : List (List Bool)) (N Q h : ℕ) :
    Spec.toTuple (mainInst Y N Q h) =
      (ProofSort.sortDedup (posList N h (2 * Q - N)), ProofSort.sortDedup (negList Y h (2 * Q - N)),
        List.replicate (N + h + (2 * Q - N)) false, []) := by
  simp [Spec.toTuple, mainInst, Spec.vecList, Spec.idxList, ProofSort.sortDedup_eq]

theorem toTuple_reduce (q : Problem.Param) (x : VertexCoverInstance) :
    Spec.toTuple (reduce q x) = reduceTuple q x := by
  unfold reduce reduceTuple
  by_cases h1 : min x.k x.graph.distinctVertices.length = x.k
  · simp only [h1, ne_eq, not_true_eq_false, ite_false, decide_true, ite_true]
    split_ifs <;> simp_all [toTuple_mainInst] <;> (exfalso; omega)
  · simp only [h1, ne_eq, not_false_eq_true, ite_true, decide_false, Bool.false_eq_true, ite_false]

theorem pt_reduceTuple (q : Problem.Param) :
    ComputableInPolyTime (reduceTuple q) encVC Spec.encTuple := by
  have hn := pt_n
  have hk := pt_kc
  have h2 : ComputableInPolyTime (fun _ : VertexCoverInstance => 2) encVC encUnary := const 2
  have hr : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length -
      2 * min x.k x.graph.distinctVertices.length) encVC encUnary := unary_sub' hn (unary_mul' h2 hk)
  have hN : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length +
      (x.graph.distinctVertices.length - 2 * min x.k x.graph.distinctVertices.length)) encVC
      encUnary := unary_add' hn hr
  have hL : ComputableInPolyTime (fun x : VertexCoverInstance =>
      2 * (min x.k x.graph.distinctVertices.length +
          (x.graph.distinctVertices.length - 2 * min x.k x.graph.distinctVertices.length)) -
          (x.graph.distinctVertices.length +
          (x.graph.distinctVertices.length - 2 * min x.k x.graph.distinctVertices.length)))
      encVC encUnary := unary_sub' (unary_mul' h2 (unary_add' hk hr)) hN
  have hc1 : ComputableInPolyTime (fun x : VertexCoverInstance =>
      decide (min x.k x.graph.distinctVertices.length = x.k)) encVC encBool :=
    decide_eq' (unary_to_binary.comp hk) (by fun_prop)
  have hc2 : ComputableInPolyTime (fun x : VertexCoverInstance =>
      decide (x.graph.distinctVertices.length < min x.k x.graph.distinctVertices.length + 2))
      encVC encBool := unary_lt' hn (unary_add' hk h2)
  have hc3 : ComputableInPolyTime (fun x : VertexCoverInstance =>
      decide (min x.k x.graph.distinctVertices.length = 0)) encVC encBool :=
    decide_eq' hk (const 0)
  have hc4 : ComputableInPolyTime (fun x : VertexCoverInstance => hasEdge x.graph) encVC
      encBool := by
    unfold hasEdge; fun_prop
  have hmain := ((ProofSort.sortDedup_polyTime.comp (pt_posList (hOf q) hN hL)).prod
    ((ProofSort.sortDedup_polyTime.comp (pt_negList (hOf q) (pt_yAll hr) hL)).prod
      ((show ComputableInPolyTime (fun x : VertexCoverInstance => List.replicate
        (x.graph.distinctVertices.length +
          (x.graph.distinctVertices.length - 2 * min x.k x.graph.distinctVertices.length) + hOf q +
          (2 * (min x.k x.graph.distinctVertices.length +
          (x.graph.distinctVertices.length - 2 * min x.k x.graph.distinctVertices.length)) -
          (x.graph.distinctVertices.length +
          (x.graph.distinctVertices.length - 2 * min x.k x.graph.distinctVertices.length)))) false)
          encVC encBits from (bitsReplicate false).comp
            (unary_add' (unary_add' hN (const (hOf q))) hL)).prod
        (const [] : ComputableInPolyTime (fun _ : VertexCoverInstance => ([] : List ℕ)) encVC
          (encList encNat)))))
  unfold reduceTuple Spec.encTuple
  exact ite hc1 (ite hc2 (const _) (ite hc3 (ite hc4 (const _) (const _)) hmain)) (const _)

theorem pt_reduce (q : Problem.Param) :
    ComputableInPolyTime (reduce q) encVC Spec.enc :=
  (pt_reduceTuple q).of_enc_eq fun x => by
    rw [← toTuple_reduce]; rfl

end ProofCore
