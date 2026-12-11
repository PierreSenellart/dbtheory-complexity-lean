import Proof.Reduction
import Proof.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length

/-!
# The reduction is computable in polynomial time

The encoded output of the reduction is computed by an explicit list program (`genC`), followed
by sorting and deduplication (`sortDedup3`), which yields exactly `Spec.enc` of the output.
-/

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

namespace Proof

section
variable {n : ℕ} (x : Fin n) (α β γ δ : List (Fin n))

def vertexPart (a : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range α.length).map (fun k => (code (.inN (.inl a) k), (α.getD k x).val,
    code (if k + 1 < α.length then .inN (.inl a) (k + 1) else .tail (.inl a))))

def legW (ℓ : Fin 4) : List (Fin n) := if ℓ.val % 2 = 0 then α else γ

def inPart (j : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.finRange 4).flatMap (fun ℓ => (List.range (legW α γ ℓ).length).map (fun k =>
    (code (.inN (.inr (j, ℓ)) k), ((legW α γ ℓ).getD k x).val,
      code (if k + 1 < (legW α γ ℓ).length then .inN (.inr (j, ℓ)) (k + 1)
        else .tail (inT (.inr (j, ℓ)))))))

def xPart (u v j : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.finRange 7).map (fun e => (code (.tail (xT u v j e)), x.val, code (.head (j, xH e))))

def outPart (j : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.finRange 6).flatMap (fun o => (List.range (outW β δ o).length).map (fun k =>
    (code (if k = 0 then .head (j, outH o) else .outN (j, o) k),
      ((outW β δ o).getD k x).val, code (.outN (j, o) (k + 1)))))

theorem polyTime_vertexPart : ComputableInPolyTime (vertexPart x α) encNat (encList encNat3) := by
  unfold vertexPart
  apply mapConst
  intro k _
  by_cases hc : k + 1 < α.length <;> simp only [hc, ↓reduceIte, code] <;> fun_prop

theorem polyTime_inPart : ComputableInPolyTime (inPart x α γ) encNat (encList encNat3) := by
  unfold inPart
  apply flatMapConst
  intro ℓ _
  apply mapConst
  intro k _
  by_cases hc : k + 1 < (legW α γ ℓ).length <;> simp only [hc, ↓reduceIte, code, inT] <;>
    fun_prop

theorem polyTime_xPart : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => xPart x p.1.1 p.1.2 p.2)
    (encPair (encPair encNat encNat) encNat) (encList encNat3) := by
  unfold xPart
  apply mapConst
  intro e _
  fin_cases e <;> simp only [xT, xH, code] <;> fun_prop

theorem polyTime_outPart : ComputableInPolyTime (outPart x β δ) encNat (encList encNat3) := by
  unfold outPart
  apply flatMapConst
  intro o _
  apply mapConst
  intro k _
  by_cases hc : k = 0 <;> simp only [hc, ↓reduceIte, code] <;> fun_prop

theorem polyTime_keptEdges :
    ComputableInPolyTime (fun I : VertexCoverInstance => keptEdges I.graph)
      encVertexCoverInstance (encList (encPair encNat encNat)) := by
  unfold keptEdges
  fun_prop

/-- The explicit list of the encoded facts. -/
def genC (I : VertexCoverInstance) : List (ℕ × ℕ × ℕ) :=
  I.graph.vertices.flatMap (vertexPart x α) ++
  (keptEdges I.graph).zipIdx.flatMap (fun p =>
    inPart x α γ p.2 ++ xPart x p.1.1 p.1.2 p.2 ++ outPart x β δ p.2)

theorem polyTime_genC :
    ComputableInPolyTime (genC x α β γ δ) encVertexCoverInstance (encList encNat3) := by
  unfold genC
  apply listAppend'
  · exact flatMapWithInput (by fun_prop) ((polyTime_vertexPart x α).comp (snd _ _))
  · refine flatMapWithInput ((zipIdx _).comp polyTime_keptEdges) ?_
    have hj : ComputableInPolyTime (fun q : VertexCoverInstance × ((ℕ × ℕ) × ℕ) => q.2.2)
        (encPair encVertexCoverInstance (encPair (encPair encNat encNat) encUnary)) encNat :=
      unary_to_binary.comp ((snd _ _).comp (snd _ _))
    have huv : ComputableInPolyTime (fun q : VertexCoverInstance × ((ℕ × ℕ) × ℕ) => q.2.1)
        (encPair encVertexCoverInstance (encPair (encPair encNat encNat) encUnary))
        (encPair encNat encNat) :=
      (fst _ _).comp (snd _ _)
    exact listAppend' (listAppend' ((polyTime_inPart x α γ).comp hj)
      ((polyTime_xPart x).comp (huv.prod hj))) ((polyTime_outPart x β δ).comp hj)

theorem inW_inr (j : ℕ) (ℓ : Fin 4) : inW α γ (.inr (j, ℓ)) = legW α γ ℓ := rfl

theorem zipIdx_eq_map_range {α' : Type} (l : List α') (d : α') :
    l.zipIdx = (List.range l.length).map (fun i => (l.getD i d, i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.length_zipIdx] at hi
  simp [List.getElem_zipIdx, List.getElem?_eq_getElem hi]

theorem genC_eq (I : VertexCoverInstance) :
    genC x α β γ δ I = (genA x α β γ δ I.graph.vertices (keptEdges I.graph)).map codeF := by
  simp only [genC, genA, List.map_append, List.map_flatMap, List.map_map]
  congr 1
  rw [zipIdx_eq_map_range _ (0, 0), List.flatMap_map]
  rfl

/-- The encoded data of the output of the reduction. -/
def redData (I : VertexCoverInstance) : List (ℕ × ℕ × ℕ) × ℕ :=
  if decide (Cslib.BitString.boundedBinaryValue I.graph.vertices.toFinset.card
      (encNat I.k).reverse = I.k) then
    (sortDedup3 (genC x α β γ δ I), I.k + 4 * (keptEdges I.graph).length)
  else ([(0, n, 0)], 0)

theorem polyTime_redData :
    ComputableInPolyTime (redData x α β γ δ) encVertexCoverInstance Spec.encData := by
  have hn : ComputableInPolyTime (fun I : VertexCoverInstance => I.graph.vertices.toFinset.card)
      encVertexCoverInstance encUnary := by
    simp_rw [← Graph.length_distinctVertices]
    fun_prop
  have hmin : ComputableInPolyTime
      (fun I : VertexCoverInstance => Cslib.BitString.boundedBinaryValue
        I.graph.vertices.toFinset.card (encNat I.k).reverse) encVertexCoverInstance encUnary :=
    bitsBoundedBinaryValueWithInput hn (bitsReverse.comp (encoding_comp (by fun_prop)))
  have hlen : ComputableInPolyTime (fun I : VertexCoverInstance => (keptEdges I.graph).length)
      encVertexCoverInstance encNat :=
    unary_to_binary.comp ((length_list _).comp polyTime_keptEdges)
  have hk : ComputableInPolyTime (fun I : VertexCoverInstance => I.k + 4 * (keptEdges I.graph).length)
      encVertexCoverInstance encNat := by
    fun_prop
  unfold redData
  exact ite ((unary_to_binary.comp hmin).decide_eq' (by fun_prop))
    ((polyTime_sortDedup3.comp (polyTime_genC x α β γ δ)).prod hk) (const _)

theorem enc_red (I : VertexCoverInstance) :
    Spec.enc (red x α β γ δ I) = Spec.encData (redData x α β γ δ I) := by
  rw [Spec.enc_apply]
  unfold red redData
  have hb : Cslib.BitString.boundedBinaryValue I.graph.vertices.toFinset.card
      (encNat I.k).reverse = min I.graph.vertices.toFinset.card I.k := by
    simp [Cslib.BitString.boundedBinaryValue_eq, Cslib.BitString.binaryValue_reverse_bits,
      encNat_apply]
  rw [hb]
  by_cases hk : I.k ≤ I.graph.vertices.toFinset.card
  · rw [if_pos hk, if_pos (by simp [min_eq_right hk])]
    simp only [database, sortedFacts_toFinset, genC_eq]
  · rw [if_neg hk, if_neg (by simp; omega)]
    simp [Spec.sortedFacts, Finset.sort_singleton]

/-- The reduction is computable in polynomial time. -/
theorem polyTime_red :
    ComputableInPolyTime (red x α β γ δ) encVertexCoverInstance Spec.enc :=
  (polyTime_redData x α β γ δ).of_enc_eq (fun I => enc_red x α β γ δ I)

end
end Proof
