import Proof.Defs

namespace Red
open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

theorem pt_addc (c : ℕ) : ComputableInPolyTime (fun B : ℕ => B + c) encNat encNat :=
  binary_add' id' (const c)

theorem pt_gadgetOf : ComputableInPolyTime gadgetOf encNat (encList encNat3) := by
  have t : ∀ (c i d : ℕ), ComputableInPolyTime (fun B : ℕ => (B + c, i, B + d)) encNat encNat3 :=
    fun c i d => (pt_addc c).prod ((const i).prod (pt_addc d))
  have t0 : ∀ (i d : ℕ), ComputableInPolyTime (fun B : ℕ => (B, i, B + d)) encNat encNat3 :=
    fun i d => id'.prod ((const i).prod (pt_addc d))
  exact (t0 2 1).cons' <| (t0 4 3).cons' <| (t 1 3 2).cons' <| (t 3 5 4).cons' <|
    (t 5 0 6).cons' <| (t 6 1 7).cons' <| (t 7 2 8).cons' <| (t 7 4 3).cons' <|
    (t 8 3 9).cons' <| (t 10 2 8).cons' (const [])

/-- Encoding of the parameters `(N, P)`: `N` in unary, `P` a list of binary pairs. -/
abbrev encPar : ℕ × List (ℕ × ℕ) ↪ List Bool := encPair encUnary (encList (encPair encNat encNat))

section
variable {γ : Type} {encIn : γ ↪ List Bool}

theorem pt_base {N j : γ → ℕ} (hN : ComputableInPolyTime N encIn encNat)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => base (N x) (j x)) encIn encNat := by
  unfold base
  exact binary_add' (binary_mul' (const 2) hN) (binary_mul' (const 11) hj)

end

theorem pt_linkFacts : ComputableInPolyTime
    (fun s : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => linkFacts s.1.1.1 s.1.1.2 s.1.2 s.2)
    (encPair (encPair encPar encUnary) encUnary) (encList encNat3) := by
  have hs := id' (encIn := encPair (encPair encPar encUnary) encUnary)
  have hN : ComputableInPolyTime (fun s : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => s.1.1.1)
      (encPair (encPair encPar encUnary) encUnary) encNat :=
    unary_to_binary.comp hs.fst'.fst'.fst'
  have hP := hs.fst'.fst'.snd'
  have hp : ComputableInPolyTime (fun s : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => s.1.2)
      (encPair (encPair encPar encUnary) encUnary) encNat :=
    unary_to_binary.comp hs.fst'.snd'
  have hju := hs.snd'
  have hj : ComputableInPolyTime (fun s : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => s.2)
      (encPair (encPair encPar encUnary) encUnary) encNat := unary_to_binary.comp hju
  have hq := listGetDWithInput hP hju (0, 0)
  have htail := binary_add' (binary_mul' (const 2) hp) (const 1)
  have hb := pt_base hN hj
  unfold linkFacts
  exact listAppend'
    (ite' (beq hq.fst' hp) ((htail.prod ((const 1).prod hb)).cons' (const [])) (const []))
    (ite' (beq hq.snd' hp)
      ((htail.prod ((const 1).prod (binary_add' hb (const 10)))).cons' (const [])) (const []))

theorem pt_vertexBlock : ComputableInPolyTime
    (fun s : (ℕ × List (ℕ × ℕ)) × ℕ => vertexBlock s.1.1 s.1.2 s.2)
    (encPair encPar encUnary) (encList encNat3) := by
  have hs := id' (encIn := encPair encPar encUnary)
  have hp : ComputableInPolyTime (fun s : (ℕ × List (ℕ × ℕ)) × ℕ => s.2)
      (encPair encPar encUnary) encNat := unary_to_binary.comp hs.snd'
  have hm : ComputableInPolyTime (fun s : (ℕ × List (ℕ × ℕ)) × ℕ => s.1.2.length)
      (encPair encPar encUnary) encUnary := (length_list _).comp hs.fst'.snd'
  unfold vertexBlock
  exact (binary_mul' (const 2) hp |>.prod ((const 0).prod
      (binary_add' (binary_mul' (const 2) hp) (const 1)))).cons'
    (flatMapWithInput (range.comp hm) pt_linkFacts)

theorem pt_triples : ComputableInPolyTime (fun q : ℕ × List (ℕ × ℕ) => triples q.1 q.2)
    encPar (encList encNat3) := by
  have hq := id' (encIn := encPar)
  have hm : ComputableInPolyTime (fun q : ℕ × List (ℕ × ℕ) => q.2.length) encPar encUnary :=
    (length_list _).comp hq.snd'
  have hg : ComputableInPolyTime (fun s : (ℕ × List (ℕ × ℕ)) × ℕ => gadgetOf (base s.1.1 s.2))
      (encPair encPar encUnary) (encList encNat3) := by
    have hs := id' (encIn := encPair encPar encUnary)
    exact pt_gadgetOf.comp (pt_base (unary_to_binary.comp hs.fst'.fst')
      (unary_to_binary.comp hs.snd'))
  unfold triples
  exact listAppend' (flatMapWithInput (range.comp hq.fst') pt_vertexBlock)
    (flatMapWithInput (range.comp hm) hg)

theorem pt_posEdges : ComputableInPolyTime (fun x : VertexCoverInstance => posEdges x.graph)
    encVertexCoverInstance (encList (encPair encNat encNat)) := by
  have hE : ComputableInPolyTime (fun x : VertexCoverInstance => VertexCover.uncoveredEdges x.graph [])
      encVertexCoverInstance (encList (encPair encNat encNat)) :=
    VertexCover.computableInPolyTime_uncoveredEdges.comp
      ((by fun_prop : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph)
        encVertexCoverInstance encGraph).prod (const []))
  have hV : ComputableInPolyTime
      (fun p : VertexCoverInstance × (ℕ × ℕ) => p.1.graph.vertices)
      (encPair encVertexCoverInstance (encPair encNat encNat)) (encList encNat) := by fun_prop
  have he := id' (encIn := encPair encVertexCoverInstance (encPair encNat encNat))
  unfold posEdges
  exact mapWithInput hE
    ((unary_to_binary.comp (idxOfWithInput hV he.snd'.fst')).prod
      (unary_to_binary.comp (idxOfWithInput hV he.snd'.snd')))

theorem pt_out : ComputableInPolyTime out encVertexCoverInstance
    (encPair (encList encNat3) encNat) := by
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.vertices.toFinset.card)
      encVertexCoverInstance encUnary := by
    simp_rw [← Graph.length_distinctVertices]
    exact (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  have hN : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.vertices.length)
      encVertexCoverInstance encUnary := by fun_prop
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat := by fun_prop
  have heq : out = fun x : VertexCoverInstance =>
      if decide (x.k ≤ x.graph.vertices.toFinset.card) then
        (triples x.graph.vertices.length (posEdges x.graph), x.k + 3 * (posEdges x.graph).length)
      else ([(0, 1, 1), (1, 4, 2)], 0) := by
    funext x
    simp only [out, decide_eq_true_eq]
  rw [heq]
  exact ite' (binary_le' hk (unary_to_binary.comp hn))
    ((pt_triples.comp (hN.prod pt_posEdges)).prod
      (binary_add' hk (binary_mul' (const 3)
        (unary_to_binary.comp ((length_list _).comp pt_posEdges)))))
    (const _)

end Red
