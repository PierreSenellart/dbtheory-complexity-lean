import Spec
import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# The reduction from vertex cover, as a list of facts computed in polynomial time

Vertex number `i` of `G.distinctVertices` (out of `n`) gets the endpoint fact
`2i →ᵃ 2i+1`. Edge number `j` of `vEdges G` (the listed edges between distinct declared
vertices), from `u` to `v`, gets the facts of the pre-gadget of Figure 13 of the paper on the
internal nodes `2n + 5j + 0..4`:
`t_u →ᵇ 1, 1 →ᶜ 2, 2 →ᵃ 3, 3 →ᵇ 4, 4 →ᶜ 5, t_v →ᵇ 4`.
The facts are produced directly in the canonical order of `Spec.sortedFacts`.
-/

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity Problem

namespace Proof

theorem factU (c1 : ℕ) (l : Letter) (c2 : ℕ) :
    ComputableInPolyTime (fun b : ℕ => (((b + c1 : ℕ), l, (b + c2 : ℕ)) : Fact)) encUnary
      Spec.encFact := by
  unfold Spec.encFact
  fun_prop

/-- The four internal facts with internal tails of an edge gadget with base node `b`. -/
def edgeBlock (b : ℕ) : List Fact :=
  [((b : ℕ), .c, (b + 1 : ℕ)), ((b + 1 : ℕ), .a, (b + 2 : ℕ)), ((b + 2 : ℕ), .b, (b + 3 : ℕ)),
    ((b + 3 : ℕ), .c, (b + 4 : ℕ))]

theorem edgeBlock_polyTime : ComputableInPolyTime edgeBlock encUnary (encList Spec.encFact) := by
  unfold edgeBlock
  exact cons' (factU 0 .c 1) (cons' (factU 1 .a 2) (cons' (factU 2 .b 3)
    (cons' (factU 3 .c 4) (const []))))

abbrev BIn := ((ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ)
abbrev encBIn : BIn ↪ List Bool :=
  encPair (encPair (encPair encUnary (encPair encUnary encUnary)) encNat) (encPair encNat encNat)

/-- The `b`-fact from vertex number `i` (named `w`) into the gadget of edge number `j`
(named `e`), if `w` is an endpoint of `e`. -/
def bFact (n i j : ℕ) (w : ℕ) (e : ℕ × ℕ) : List Fact :=
  if decide (e.1 = w) then [((2 * i + 1 : ℕ), .b, (2 * n + 5 * j : ℕ))]
    else if decide (e.2 = w) then [((2 * i + 1 : ℕ), .b, (2 * n + 5 * j + 3 : ℕ))] else []

theorem bFact_polyTime : ComputableInPolyTime (fun p : BIn =>
    bFact p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) encBIn (encList Spec.encFact) := by
  unfold bFact
  have h1 : ComputableInPolyTime (fun p : BIn => decide (p.2.1 = p.1.2)) encBIn encBool := by
    fun_prop
  have h2 : ComputableInPolyTime (fun p : BIn => decide (p.2.2 = p.1.2)) encBIn encBool := by
    fun_prop
  have hi : ComputableInPolyTime (fun p : BIn => 2 * p.1.1.2.1 + 1) encBIn encNat := by
    fun_prop
  have hh : ComputableInPolyTime (fun p : BIn => 2 * p.1.1.1 + 5 * p.1.1.2.2) encBIn encNat := by
    fun_prop
  have hh3 : ComputableInPolyTime (fun p : BIn => 2 * p.1.1.1 + 5 * p.1.1.2.2 + 3) encBIn
      encNat := by
    fun_prop
  have hf1 : ComputableInPolyTime (fun p : BIn => (((2 * p.1.1.2.1 + 1 : ℕ), Letter.b,
      (2 * p.1.1.1 + 5 * p.1.1.2.2 : ℕ)) : Fact)) encBIn Spec.encFact := by
    unfold Spec.encFact
    exact hi.prod ((const Letter.b).prod hh)
  have hf2 : ComputableInPolyTime (fun p : BIn => (((2 * p.1.1.2.1 + 1 : ℕ), Letter.b,
      (2 * p.1.1.1 + 5 * p.1.1.2.2 + 3 : ℕ)) : Fact)) encBIn Spec.encFact := by
    unfold Spec.encFact
    exact hi.prod ((const Letter.b).prod hh3)
  exact ite h1 (cons' hf1 (const [])) (ite h2 (cons' hf2 (const [])) (const []))

/-- The listed edges between distinct declared vertices. -/
def vEdges (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter (fun e => decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) &&
    decide (e.1 ≠ e.2))

theorem vEdges_polyTime :
    ComputableInPolyTime vEdges encGraph (encList (encPair encNat encNat)) := by
  unfold vEdges encGraph
  fun_prop

def edgeFacts (n : ℕ) (E : List (ℕ × ℕ)) : List Fact :=
  E.zipIdx.flatMap (fun q => edgeBlock (2 * n + 5 * q.2))

theorem edgeFacts_polyTime : ComputableInPolyTime
    (fun G : Graph => edgeFacts G.distinctVertices.length (vEdges G)) encGraph
    (encList Spec.encFact) := by
  unfold edgeFacts
  refine flatMapWithInput ((zipIdx _).comp vEdges_polyTime) ?_
  refine edgeBlock_polyTime.comp ?_
  fun_prop

def vertexFacts (V : List ℕ) (E : List (ℕ × ℕ)) : List Fact :=
  V.zipIdx.flatMap (fun p => ((2 * p.2 : ℕ), .a, (2 * p.2 + 1 : ℕ)) ::
    E.zipIdx.flatMap (fun q => bFact V.length p.2 q.2 p.1 q.1))

theorem vertexFacts_polyTime : ComputableInPolyTime
    (fun G : Graph => vertexFacts G.distinctVertices (vEdges G)) encGraph
    (encList Spec.encFact) := by
  unfold vertexFacts
  refine flatMapWithInput ((zipIdx _).comp (by fun_prop)) ?_
  refine cons' ?_ ?_
  · unfold Spec.encFact
    fun_prop
  refine flatMapWithInput ((zipIdx _).comp (vEdges_polyTime.comp (by fun_prop))) ?_
  have hg : ComputableInPolyTime (fun p : (Graph × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) =>
      ((((p.1.1.distinctVertices.length, p.1.2.2, p.2.2), p.1.2.1), p.2.1) : BIn))
      (encPair (encPair encGraph (encPair encNat encUnary))
        (encPair (encPair encNat encNat) encUnary)) encBIn := by
    fun_prop
  exact bFact_polyTime.comp hg

/-- The facts of the database encoding `G`, in canonical order. -/
def facts (G : Graph) : List Fact :=
  vertexFacts G.distinctVertices (vEdges G) ++ edgeFacts G.distinctVertices.length (vEdges G)

theorem facts_polyTime : ComputableInPolyTime facts encGraph (encList Spec.encFact) :=
  listAppend' vertexFacts_polyTime edgeFacts_polyTime

/-- A fixed no-instance: a database with an `ab`-walk, and `k = 0`. -/
def noFacts : List Fact := [((0 : ℕ), .a, (1 : ℕ)), ((1 : ℕ), .b, (2 : ℕ))]

/-- The output of the reduction, as the sorted list of facts and the bound. Targets `k` above the
number of vertices (never vertex covers in the library's convention) go to a no-instance. -/
def out (x : VertexCoverInstance) : List Fact × ℕ :=
  if decide (x.k ≤ x.graph.distinctVertices.length) then
    (facts x.graph, x.k + 3 * (vEdges x.graph).length) else (noFacts, 0)

theorem out_polyTime : ComputableInPolyTime out encVertexCoverInstance
    (encPair (encList Spec.encFact) encNat) := by
  unfold out
  have hc : ComputableInPolyTime (fun x : VertexCoverInstance =>
      decide (x.k ≤ x.graph.distinctVertices.length)) encVertexCoverInstance encBool :=
    binary_le' (by fun_prop) (unary_to_binary.comp (by fun_prop))
  have hm : ComputableInPolyTime (fun x : VertexCoverInstance => (vEdges x.graph).length)
      encVertexCoverInstance encUnary :=
    (length_list _).comp (vEdges_polyTime.comp (by fun_prop))
  refine ite hc ((facts_polyTime.comp (by fun_prop)).prod ?_) (const _)
  exact binary_add' (by fun_prop) (unary_to_binary.comp (by fun_prop))

/-- The reduction. -/
def reduce (x : VertexCoverInstance) : Problem.Instance :=
  ⟨(out x).1.toFinset, (out x).2⟩

end Proof
