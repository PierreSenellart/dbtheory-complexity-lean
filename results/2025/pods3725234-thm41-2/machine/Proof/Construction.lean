import Spec
import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

namespace Proof

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Edges of `G` between two distinct declared vertices. -/
def goodEdge (G : Graph) (e : ℕ × ℕ) : Bool :=
  decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) && decide (e.1 ≠ e.2)

def goodEdges (G : Graph) : List (ℕ × ℕ) := G.edges.filter (goodEdge G)

/-- vertex parts (negative, first positive, second positive) of an edge. -/
def edgeParts (D : List ℕ) (e : ℕ × ℕ) : List Bool × List Bool × List Bool :=
  (false :: false :: D.map (fun w => decide (w = e.1) || decide (w = e.2)),
   false :: false :: D.map (fun w => decide (w = e.1)),
   false :: false :: D.map (fun w => decide (w = e.2)))

def extraParts (D : List ℕ) : List Bool × List Bool × List Bool :=
  (true :: true :: D.map (fun _ => false),
   true :: false :: D.map (fun _ => false),
   false :: true :: D.map (fun _ => false))

def slots (r : ℕ) (G : Graph) : List (List Bool × List Bool × List Bool) :=
  (extraParts G.distinctVertices :: (goodEdges G).map (edgeParts G.distinctVertices)).flatMap
    (fun t => List.replicate (r + 1) t)

def onehot (M p : ℕ) : List Bool :=
  List.replicate p false ++ true :: List.replicate (M - p - 1) false

def desc2 (a b : List Bool) : List (List Bool) := if decide (a ≤ b) then [b, a] else [a, b]

abbrev Slot : Type := List Bool × List Bool × List Bool

def lenZip (r : ℕ) (G : Graph) : ℕ × List (Slot × ℕ) := ((slots r G).length, (slots r G).zipIdx)

def negCore (x : ℕ × List (Slot × ℕ)) : List (List Bool) :=
  x.2.map (fun q => onehot x.1 q.2 ++ q.1.1)

def posCore (x : ℕ × List (Slot × ℕ)) : List (List Bool) :=
  x.2.flatMap (fun q => desc2 (onehot x.1 q.2 ++ q.1.2.1) (onehot x.1 q.2 ++ q.1.2.2))

def negList (r : ℕ) (G : Graph) : List (List Bool) := (negCore (lenZip r G)).reverse

def posList (r : ℕ) (G : Graph) : List (List Bool) := (posCore (lenZip r G)).reverse

def dimN (r : ℕ) (G : Graph) : ℕ := (slots r G).length + 2 + G.distinctVertices.length

def target (x : VertexCoverInstance) : ℕ :=
  if x.k ≤ x.graph.distinctVertices.length then x.k + 1 else 0

def rawOf (r : ℕ) (x : VertexCoverInstance) : Spec.Raw :=
  (dimN r x.graph, posList r x.graph, negList r x.graph,
    List.replicate (dimN r x.graph) false, target x)

section poly

@[local fun_prop]
theorem poly_goodEdges : ComputableInPolyTime goodEdges encGraph (encList (encPair encNat encNat)) := by
  unfold goodEdges goodEdge
  fun_prop

@[local fun_prop]
theorem poly_extraParts : ComputableInPolyTime (fun D : List ℕ => extraParts D) (encList encNat)
    (encPair encBits (encPair encBits encBits)) := by
  unfold extraParts
  fun_prop

@[local fun_prop]
theorem poly_edgeParts : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => edgeParts p.1 p.2)
    (encPair (encList encNat) (encPair encNat encNat))
    (encPair encBits (encPair encBits encBits)) := by
  unfold edgeParts
  fun_prop

@[local fun_prop]
theorem poly_slots (r : ℕ) : ComputableInPolyTime (slots r) encGraph
    (encList (encPair encBits (encPair encBits encBits))) := by
  unfold slots
  have h1 : ComputableInPolyTime (fun G : Graph =>
      extraParts G.distinctVertices :: (goodEdges G).map (edgeParts G.distinctVertices)) encGraph
      (encList (encPair encBits (encPair encBits encBits))) := by
    fun_prop
  have h2 : ComputableInPolyTime (fun t : List Bool × List Bool × List Bool =>
      List.replicate (r + 1) t) (encPair encBits (encPair encBits encBits))
      (encList (encPair encBits (encPair encBits encBits))) := by
    fun_prop
  fun_prop

@[local fun_prop]
theorem poly_onehot : ComputableInPolyTime (fun p : ℕ × ℕ => onehot p.1 p.2)
    (encPair encUnary encUnary) encBits := by
  unfold onehot
  fun_prop

@[local fun_prop]
theorem poly_desc2 : ComputableInPolyTime (fun p : List Bool × List Bool => desc2 p.1 p.2)
    (encPair encBits encBits) (encList encBits) := by
  unfold desc2
  exact ite' (encC := encBool) ComputableInPolyTime.bits_lex_le (by fun_prop) (by fun_prop)

abbrev encS : Slot ↪ List Bool :=
  encPair encBits (encPair encBits encBits)

abbrev encLZ : (ℕ × List (Slot × ℕ)) ↪ List Bool := encPair encUnary (encList (encPair encS encUnary))

abbrev encLZS : ((ℕ × List (Slot × ℕ)) × (Slot × ℕ)) ↪ List Bool :=
  encPair encLZ (encPair encS encUnary)

theorem poly_onehot' : ComputableInPolyTime
    (fun p : (ℕ × List (Slot × ℕ)) × (Slot × ℕ) => onehot p.1.1 p.2.2) encLZS encBits :=
  poly_onehot.comp (g := fun p : (ℕ × List (Slot × ℕ)) × (Slot × ℕ) => (p.1.1, p.2.2))
    (by fun_prop)

theorem poly_negCore : ComputableInPolyTime negCore encLZ (encList encBits) := by
  refine mapWithInput (f := fun (x : ℕ × List (Slot × ℕ))
    (q : Slot × ℕ) => onehot x.1 q.2 ++ q.1.1) (snd _ _) ?_
  have h2 : ComputableInPolyTime (fun p : (ℕ × List (Slot × ℕ)) × (Slot × ℕ) => p.2.1.1)
      encLZS encBits := by fun_prop
  exact bitsAppend poly_onehot' h2

theorem poly_posCore : ComputableInPolyTime posCore encLZ (encList encBits) := by
  refine flatMapWithInput (f := fun (x : ℕ × List (Slot × ℕ))
    (q : Slot × ℕ) => desc2 (onehot x.1 q.2 ++ q.1.2.1)
    (onehot x.1 q.2 ++ q.1.2.2)) (snd _ _) ?_
  have h2 : ComputableInPolyTime (fun p : (ℕ × List (Slot × ℕ)) × (Slot × ℕ) => p.2.1.2.1)
      encLZS encBits := by fun_prop
  have h3 : ComputableInPolyTime (fun p : (ℕ × List (Slot × ℕ)) × (Slot × ℕ) => p.2.1.2.2)
      encLZS encBits := by fun_prop
  exact poly_desc2.comp (f := fun p : List Bool × List Bool => desc2 p.1 p.2)
    ((bitsAppend poly_onehot' h2).prod (bitsAppend poly_onehot' h3))

theorem poly_lenZip (r : ℕ) : ComputableInPolyTime (lenZip r) encGraph encLZ := by
  have h := poly_slots r
  exact ((length_list _).comp h).prod ((zipIdx _).comp h)

@[local fun_prop]
theorem poly_negList (r : ℕ) : ComputableInPolyTime (negList r) encGraph (encList encBits) :=
  (listReverse encBits).comp (poly_negCore.comp (poly_lenZip r))

@[local fun_prop]
theorem poly_posList (r : ℕ) : ComputableInPolyTime (posList r) encGraph (encList encBits) :=
  (listReverse encBits).comp (poly_posCore.comp (poly_lenZip r))

theorem poly_dimN (r : ℕ) : ComputableInPolyTime (dimN r) encGraph encUnary := by
  have h := poly_slots r
  have h1 : ComputableInPolyTime (fun G => (slots r G).length) encGraph encUnary :=
    (length_list _).comp h
  have h2 : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (length_list _).comp Graph.computableInPolyTime_distinctVertices
  unfold dimN
  exact unary_add' (unary_add' h1 (const 2)) h2

theorem poly_target : ComputableInPolyTime target encVertexCoverInstance encNat := by
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := by
    fun_prop
  have hmin : ComputableInPolyTime
      (fun x : VertexCoverInstance => Cslib.BitString.boundedBinaryValue
        x.graph.distinctVertices.length (encNat x.k).reverse) encVertexCoverInstance encUnary :=
    bitsBoundedBinaryValueWithInput hn
      (bitsReverse.comp (encoding_comp (by fun_prop)))
  have heq : target = fun x : VertexCoverInstance =>
      if decide (Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
          (encNat x.k).reverse = x.k)
        then Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
          (encNat x.k).reverse + 1
        else 0 := by
    funext x
    simp only [target, Bool.decide_iff, encNat_apply,
      Cslib.BitString.boundedBinaryValue_eq, Cslib.BitString.binaryValue_reverse_bits,
      min_eq_right_iff]
    split_ifs with h
    · rw [min_eq_right h]
    · rfl
  rw [heq]
  exact ite' ((unary_to_binary.comp hmin).decide_eq' (by fun_prop))
      (unary_to_binary.comp (unary_add.comp (hmin.prod (const 1))))
      (const 0)

theorem poly_rawOf (r : ℕ) : ComputableInPolyTime (rawOf r) encVertexCoverInstance Spec.encRaw := by
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph)
      encVertexCoverInstance encGraph := by fun_prop
  have hd := (poly_dimN r).comp hG
  unfold rawOf Spec.encRaw
  exact (unary_to_binary.comp hd).prod (((poly_posList r).comp hG).prod
    (((poly_negList r).comp hG).prod (((bitsReplicate false).comp hd).prod poly_target)))

end poly

end Proof
