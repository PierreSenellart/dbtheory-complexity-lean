import Spec
import CslibFrontier.Computability.Complexity.Problems.VertexCover

/-!
# The reduction from vertex cover to `RES_set(abcd|bef)`

Following the gadget method of the paper (Proposition 4.11 with the gadget of Figure 16), a
graph `G` is encoded as the database `Ξ` that has one fact `s_u -a-> t_u` per vertex `u` and one
copy of the pre-gadget of Figure 16 per (declared, non-loop) edge `(u, v)`, glued at `t_u`
(in-element) and `t_v` (out-element).

Node identifiers: `s_u = 13 u`, `t_u = 13 u + 1`, and the internal node `i ∈ {1, …, 11}` of the
gadget copy of the `j`-th edge is `13 j + i + 1`.
-/

namespace Proof

open Problem Cslib.Complexity

/-- Source node `s_u` of the endpoint fact of vertex `u`. -/
def sN (u : ℕ) : ℕ := 13 * u

/-- Node `t_u`, the in/out element of vertex `u`. -/
def tN (u : ℕ) : ℕ := 13 * u + 1

/-- Internal node `i` (with `1 ≤ i ≤ 11`) of the gadget copy number `j`. -/
def gN (j i : ℕ) : ℕ := 13 * j + i + 1

/-- The endpoint fact `s_u -a-> t_u` of vertex `u`. -/
def vFact (u : ℕ) : Fact := (sN u, .a, tN u)

/-- The copy number `j` of the pre-gadget of Figure 16, for the edge `(u, v)`
(in-element `t_u`, out-element `t_v`). -/
def gadget (j u v : ℕ) : List Fact :=
  [(tN u, .b, gN j 1), (gN j 1, .c, gN j 2), (gN j 2, .d, gN j 3), (gN j 1, .e, gN j 4),
   (gN j 4, .f, gN j 5), (gN j 6, .a, gN j 7), (gN j 7, .b, gN j 8), (gN j 8, .e, gN j 4),
   (gN j 8, .c, gN j 9), (gN j 9, .d, gN j 10), (tN v, .b, gN j 11), (gN j 11, .c, gN j 9)]

/-- Whether a listed edge joins two distinct declared vertices. -/
def isGoodEdge (G : Graph) (e : ℕ × ℕ) : Bool :=
  decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) && decide (e.1 ≠ e.2)

/-- The listed edges joining two distinct declared vertices. -/
def goodEdges (G : Graph) : List (ℕ × ℕ) := G.edges.filter (isGoodEdge G)

/-- The facts of the encoding of `G`, as a list (possibly with repetitions). -/
def rawFacts (G : Graph) : List Fact :=
  G.vertices.map vFact ++ (goodEdges G).zipIdx.flatMap (fun p => gadget p.2 p.1.1 p.1.2)

/-- The database `Ξ` encoding `G`. -/
def db (G : Graph) : Database := (rawFacts G).toFinset

/-- The image instance `(Ξ, k + 2 m)`, where `m` is the number of gadget copies. -/
def target (x : VertexCoverInstance) : Problem.Instance :=
  ⟨db x.graph, x.k + 2 * (goodEdges x.graph).length⟩

/-- The guard: the target size is at most the number of distinct declared vertices. -/
def guard (x : VertexCoverInstance) : Bool :=
  decide (x.k ≤ x.graph.vertices.toFinset.card)

/-- A fixed no-instance: a single `bef`-walk, and threshold `0`. -/
def noInst : Problem.Instance := ⟨{(0, .b, 1), (1, .e, 2), (2, .f, 3)}, 0⟩

end Proof
