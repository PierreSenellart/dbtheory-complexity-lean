import Spec
import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime

open Turing.MultiTapeTM Cslib.Complexity

namespace Proof.Red

def eps (k : ℕ) : List ℚ := (List.range ((k+1)/2)).map (fun h : ℕ => 1 / ((h:ℚ) + 4))

def negVec (L : List ℕ) (e : ℕ × ℕ) (ε : ℚ) : List ℚ :=
  L.map (fun w => if w = e.1 ∨ w = e.2 then 1 + ε else 0)

def posVec (L : List ℕ) (a b : ℕ) (ε : ℚ) : List ℚ :=
  L.map (fun w => if w = a then ε else if w = b then 1 + ε else 0)

def goodEdges (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter (fun e => decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) && decide (e.1 ≠ e.2))

def ofTuple (t : List (List ℚ) × (List (List ℚ) × (List ℚ × ℕ))) : Problem.Instance :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

theorem ofTuple_polyTime : ComputableInPolyTime ofTuple Spec.encTuple Spec.enc :=
  ComputableInPolyTime.of_eq fun _ => rfl

def negBlock (k : ℕ) (p : List ℕ × (ℕ × ℕ)) : List (List ℚ) :=
  (eps k).map (fun ε => negVec p.1 p.2 ε)

def posBlock (k : ℕ) (p : List ℕ × (ℕ × ℕ)) : List (List ℚ) :=
  (eps k).flatMap (fun ε => [posVec p.1 p.2.1 p.2.2 ε, posVec p.1 p.2.2 p.2.1 ε])

def mainTuple (k : ℕ) (x : VertexCoverInstance) : List (List ℚ) × (List (List ℚ) × (List ℚ × ℕ)) :=
  ((goodEdges x.graph).flatMap (fun e => posBlock k (x.graph.distinctVertices, e)),
   ((goodEdges x.graph).flatMap (fun e => negBlock k (x.graph.distinctVertices, e)),
   (x.graph.distinctVertices.map (fun _ => (0:ℚ)), x.k)))

def yesTuple (k : ℕ) : List (List ℚ) × (List (List ℚ) × (List ℚ × ℕ)) :=
  ((List.range k).map (fun i : ℕ => [(i:ℚ)]), ([], ([0], 1)))

def noTuple : List (List ℚ) × (List (List ℚ) × (List ℚ × ℕ)) := ([], ([], ([], 0)))

def redTuple (k : ℕ) (x : VertexCoverInstance) : List (List ℚ) × (List (List ℚ) × (List ℚ × ℕ)) :=
  if decide (x.k ≤ x.graph.distinctVertices.length) then
    (if (goodEdges x.graph).isEmpty then yesTuple k else mainTuple k x)
  else noTuple


abbrev EncLE := encPair (encList encNat) (encPair encNat encNat)

theorem negVec_polyTime : ComputableInPolyTime (fun p : (List ℕ × (ℕ × ℕ)) × ℚ => negVec p.1.1 p.1.2 p.2)
   (encPair EncLE encRat) (encList encRat) := by
  unfold negVec; fun_prop

theorem posVec_polyTime : ComputableInPolyTime (fun p : (List ℕ × (ℕ × ℕ)) × ℚ => posVec p.1.1 p.1.2.1 p.1.2.2 p.2)
   (encPair EncLE encRat) (encList encRat) := by
  unfold posVec; fun_prop

theorem posVec_swap_polyTime : ComputableInPolyTime (fun p : (List ℕ × (ℕ × ℕ)) × ℚ => posVec p.1.1 p.1.2.2 p.1.2.1 p.2)
   (encPair EncLE encRat) (encList encRat) := by
  unfold posVec; fun_prop

theorem negBlock_polyTime (k : ℕ) : ComputableInPolyTime (negBlock k) EncLE (encList (encList encRat)) :=
  ComputableInPolyTime.mapWithInput (encA := encRat) (ComputableInPolyTime.const _) negVec_polyTime

theorem posBlock_polyTime (k : ℕ) : ComputableInPolyTime (posBlock k)
    EncLE (encList (encList encRat)) := by
  refine ComputableInPolyTime.flatMapWithInput (encA := encRat) (ComputableInPolyTime.const _) ?_
  have h1 := posVec_polyTime
  have h2 := posVec_swap_polyTime
  fun_prop

theorem goodEdges_polyTime : ComputableInPolyTime goodEdges encGraph (encList (encPair encNat encNat)) := by
  unfold goodEdges; fun_prop

theorem mainTuple_polyTime (k : ℕ) : ComputableInPolyTime (mainTuple k) encVertexCoverInstance Spec.encTuple := by
  have hE : ComputableInPolyTime (fun x : VertexCoverInstance => goodEdges x.graph) encVertexCoverInstance
      (encList (encPair encNat encNat)) := goodEdges_polyTime.comp (by fun_prop)
  have hL : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices) encVertexCoverInstance
      (encList encNat) := by fun_prop
  have h1 : ComputableInPolyTime (fun x : VertexCoverInstance =>
      (goodEdges x.graph).flatMap (fun e => posBlock k (x.graph.distinctVertices, e)))
      encVertexCoverInstance (encList (encList encRat)) :=
    ComputableInPolyTime.flatMapWithInput hE ((posBlock_polyTime k).comp
      ((hL.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
  have h2 : ComputableInPolyTime (fun x : VertexCoverInstance =>
      (goodEdges x.graph).flatMap (fun e => negBlock k (x.graph.distinctVertices, e)))
      encVertexCoverInstance (encList (encList encRat)) :=
    ComputableInPolyTime.flatMapWithInput hE ((negBlock_polyTime k).comp
      ((hL.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
  unfold mainTuple Spec.encTuple Spec.encVecs Spec.encVec
  fun_prop
theorem redTuple_polyTime (k : ℕ) : ComputableInPolyTime (redTuple k) encVertexCoverInstance Spec.encTuple := by
  have := mainTuple_polyTime k
  unfold redTuple goodEdges
  fun_prop

end Proof.Red
