import Proof.Sort
import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# The reduction from vertex cover: the encoding database `Ξ` and its computation

Domain elements of `Ξ`: `s_u = 3u`, `t_u = 3u + 1`, and the internal element of the `i`-th copy
of the gadget for an element `x` of the gadget is `3 ⟪i, x⟫ + 2`.
-/

namespace Proof

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-- The vertex fact `s_u -a-> t_u`. -/
def vfact (a u : ℕ) : ℕ × ℕ × ℕ := (3 * u, a, 3 * u + 1)

/-- Renaming of an element `x` of the gadget in the `i`-th copy, for the edge `(u, v)`. -/
def psi (tIn tOut i u v x : ℕ) : ℕ :=
  if x = tIn then 3 * u + 1 else if x = tOut then 3 * v + 1 else 3 * Nat.pair i x + 2

/-- Renaming of a gadget fact in the `i`-th copy, for the edge `(u, v)`. -/
def cfact (tIn tOut i u v : ℕ) (g : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (psi tIn tOut i u v g.1, g.2.1, psi tIn tOut i u v g.2.2)

/-- The edges between two distinct declared vertices. -/
def goodEdges (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter (fun e => decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) &&
    !decide (e.1 = e.2))

/-- The facts of the encoding `Ξ`. -/
def factList (a tIn tOut : ℕ) (Dl : List (ℕ × ℕ × ℕ)) (G : Graph) : List (ℕ × ℕ × ℕ) :=
  G.vertices.map (vfact a) ++
    (goodEdges G).zipIdx.flatMap (fun p => Dl.map (cfact tIn tOut p.2 p.1.1 p.1.2))

/-- The reduction. -/
def redInst (a tIn tOut : ℕ) (Dl : List (ℕ × ℕ × ℕ)) (c : ℕ) (bad : Problem.Instance)
    (x : VertexCoverInstance) : Problem.Instance :=
  if x.graph.vertices.toFinset.card < x.k then bad
  else ⟨(factList a tIn tOut Dl x.graph).toFinset, x.k + (goodEdges x.graph).length * c⟩

/-- The word computed by the machine. -/
def redWord (a tIn tOut : ℕ) (Dl : List (ℕ × ℕ × ℕ)) (c : ℕ) (bad : Problem.Instance)
    (x : VertexCoverInstance) : List (List Bool) × ℕ :=
  if decide (x.graph.distinctVertices.length < x.k) then (Spec.factWords bad, bad.k)
  else (sortWords ((factList a tIn tOut Dl x.graph).map Spec.encFact),
    x.k + (goodEdges x.graph).length * c)

theorem enc_redInst (a tIn tOut : ℕ) (Dl : List (ℕ × ℕ × ℕ)) (c : ℕ) (bad : Problem.Instance)
    (x : VertexCoverInstance) :
    Spec.enc (redInst a tIn tOut Dl c bad x) =
      encPair (encList encBits) encNat (redWord a tIn tOut Dl c bad x) := by
  unfold redInst redWord
  rw [Graph.length_distinctVertices]
  split_ifs with h1 h2 h2
  · rfl
  · simp at h2; omega
  · simp at h2; omega
  · change Spec.encRaw _ = _
    unfold Spec.encRaw Spec.factWords
    congr 2
    rw [sortWords_eq_sort]
    congr 1
    ext w
    simp

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem const_mul_add_polyTime (b d : ℕ) {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => b * f x + d) encIn encNat :=
  binary_add' (binary_mul' (const b) hf) (const d)

theorem psi_polyTime (tIn tOut x : ℕ) {i u v : γ → ℕ}
    (hi : ComputableInPolyTime i encIn encNat) (hu : ComputableInPolyTime u encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun y => psi tIn tOut (i y) (u y) (v y) x) encIn encNat := by
  unfold psi
  by_cases h1 : x = tIn
  · simp only [h1, ite_true]
    exact const_mul_add_polyTime 3 1 hu
  · by_cases h2 : x = tOut
    · simp only [if_neg h1, if_pos h2]
      exact const_mul_add_polyTime 3 1 hv
    · simp only [if_neg h1, if_neg h2]
      exact const_mul_add_polyTime 3 2 (binary_pair' hi (const x))

theorem cfact_polyTime (tIn tOut : ℕ) (g : ℕ × ℕ × ℕ) {i u v : γ → ℕ}
    (hi : ComputableInPolyTime i encIn encNat) (hu : ComputableInPolyTime u encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun y => cfact tIn tOut (i y) (u y) (v y) g) encIn
      (encPair encNat (encPair encNat encNat)) :=
  (psi_polyTime tIn tOut g.1 hi hu hv).prod
    ((const g.2.1).prod (psi_polyTime tIn tOut g.2.2 hi hu hv))

theorem goodEdges_polyTime :
    ComputableInPolyTime (fun x : VertexCoverInstance => goodEdges x.graph)
      encVertexCoverInstance (encList (encPair encNat encNat)) := by
  unfold goodEdges
  have hv : ComputableInPolyTime (fun p : VertexCoverInstance × (ℕ × ℕ) => p.1.graph.vertices)
      (encPair encVertexCoverInstance (encPair encNat encNat)) (encList encNat) := by fun_prop
  have h1 : ComputableInPolyTime (fun p : VertexCoverInstance × (ℕ × ℕ) => p.2.1)
      (encPair encVertexCoverInstance (encPair encNat encNat)) encNat := by fun_prop
  have h2 : ComputableInPolyTime (fun p : VertexCoverInstance × (ℕ × ℕ) => p.2.2)
      (encPair encVertexCoverInstance (encPair encNat encNat)) encNat := by fun_prop
  refine filterWithInput (by fun_prop) ?_
  exact bool_and' (bool_and' (decide_mem hv h1) (decide_mem hv h2))
    (bool_not.comp (decide_eq' h1 h2))

theorem factList_polyTime (a tIn tOut : ℕ) (Dl : List (ℕ × ℕ × ℕ)) :
    ComputableInPolyTime (fun x : VertexCoverInstance => factList a tIn tOut Dl x.graph)
      encVertexCoverInstance (encList (encPair encNat (encPair encNat encNat))) := by
  unfold factList
  have hverts : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.vertices)
      encVertexCoverInstance (encList encNat) := by fun_prop
  have hvf : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.graph.vertices.map (vfact a))
      encVertexCoverInstance (encList (encPair encNat (encPair encNat encNat))) := by
    refine mapWithInput (f := fun _ u => vfact a u) hverts ?_
    unfold vfact
    have hu : ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => p.2)
        (encPair encVertexCoverInstance encNat) encNat := snd _ _
    exact (const_mul_add_polyTime 3 0 hu).prod
      ((const (encOut := encNat) a).prod (const_mul_add_polyTime 3 1 hu))
      |>.of_enc_eq (fun p => by simp)
  have hz : ComputableInPolyTime (fun x : VertexCoverInstance => (goodEdges x.graph).zipIdx)
      encVertexCoverInstance (encList (encPair (encPair encNat encNat) encUnary)) :=
    (zipIdx _).comp goodEdges_polyTime
  have hcopies : ComputableInPolyTime
      (fun x : VertexCoverInstance => (goodEdges x.graph).zipIdx.flatMap
        (fun p => Dl.map (cfact tIn tOut p.2 p.1.1 p.1.2)))
      encVertexCoverInstance (encList (encPair encNat (encPair encNat encNat))) := by
    refine flatMapWithInput (f := fun _ p => Dl.map (cfact tIn tOut p.2 p.1.1 p.1.2)) hz ?_
    refine mapConst Dl (f := fun (p : VertexCoverInstance × ((ℕ × ℕ) × ℕ)) g =>
      cfact tIn tOut p.2.2 p.2.1.1 p.2.1.2 g) fun g _ => ?_
    have hi : ComputableInPolyTime
        (fun p : VertexCoverInstance × ((ℕ × ℕ) × ℕ) => p.2.2)
        (encPair encVertexCoverInstance (encPair (encPair encNat encNat) encUnary)) encNat :=
      unary_to_binary.comp ((snd _ _).comp (snd _ _))
    have hu : ComputableInPolyTime
        (fun p : VertexCoverInstance × ((ℕ × ℕ) × ℕ) => p.2.1.1)
        (encPair encVertexCoverInstance (encPair (encPair encNat encNat) encUnary)) encNat :=
      (fst _ _).comp ((fst _ _).comp (snd _ _))
    have hv : ComputableInPolyTime
        (fun p : VertexCoverInstance × ((ℕ × ℕ) × ℕ) => p.2.1.2)
        (encPair encVertexCoverInstance (encPair (encPair encNat encNat) encUnary)) encNat :=
      (snd _ _).comp ((fst _ _).comp (snd _ _))
    exact cfact_polyTime tIn tOut g hi hu hv
  exact listAppend' hvf hcopies

theorem redWord_polyTime (a tIn tOut : ℕ) (Dl : List (ℕ × ℕ × ℕ)) (c : ℕ)
    (bad : Problem.Instance) :
    ComputableInPolyTime (redWord a tIn tOut Dl c bad) encVertexCoverInstance
      (encPair (encList encBits) encNat) := by
  unfold redWord
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := by fun_prop
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat := by fun_prop
  have hcond := binary_lt' (unary_to_binary.comp hn) hk
  have hwords : ComputableInPolyTime
      (fun x : VertexCoverInstance => (factList a tIn tOut Dl x.graph).map Spec.encFact)
      encVertexCoverInstance (encList encBits) := by
    refine mapWithInput (f := fun _ f => Spec.encFact f) (factList_polyTime a tIn tOut Dl) ?_
    exact encoding_comp (output := encPair encNat (encPair encNat encNat)) (snd _ _)
  have hlen : ComputableInPolyTime (fun x : VertexCoverInstance => (goodEdges x.graph).length)
      encVertexCoverInstance encNat :=
    unary_to_binary.comp ((length (encPair encNat encNat) (encL := encList (encPair encNat encNat))).comp goodEdges_polyTime)
  exact ite' hcond (const _)
    ((sortWords_polyTime hwords).prod (binary_add' hk (binary_mul' hlen (const c))))

theorem redInst_polyTime (a tIn tOut : ℕ) (Dl : List (ℕ × ℕ × ℕ)) (c : ℕ)
    (bad : Problem.Instance) :
    ComputableInPolyTime (redInst a tIn tOut Dl c bad) encVertexCoverInstance Spec.enc :=
  (redWord_polyTime a tIn tOut Dl c bad).of_enc_eq (enc_redInst a tIn tOut Dl c bad)

end PolyTime

end Proof
