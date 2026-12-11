import Problem
import CslibFrontier.Computability.Complexity.Problems.VertexCover

/-!
# The reduction from vertex cover to `Res_set(axb|cxd)`

Following Propositions 4.11 and 4.13 of the full version of the paper: every edge `(u, v)` of the
input graph (oriented as listed) is replaced by a copy of the hardness gadget of Figure 4a, glued
to the endpoint facts `s_u --a--> t_u` and `s_v --a--> t_v`.

Node identifiers: `s_u = 32 u`, `t_u = 32 u + 1`, and internal node `i ∈ {1, …, 16}` of the copy
number `j` is `32 j + 1 + i`.
-/

namespace Proof

open Problem Cslib.Complexity

/-- Internal node `i` of gadget copy `j`. -/
abbrev nd (j i : ℕ) : ℕ := 32 * j + 1 + i

/-- The endpoint fact `s_w --a--> t_w` of vertex `w`. -/
abbrev F (w : ℕ) : Fact := (32 * w, Letter.a, 32 * w + 1)

/-- The completed gadget for the edge `(u, v)`, copy `j` (Figure 4a of the full version). -/
def gadget (u v j : ℕ) : List Fact :=
  [F u, F v,
   (32 * u + 1, .x, nd j 1), (nd j 1, .b, nd j 2), (nd j 1, .d, nd j 3),
   (nd j 5, .a, nd j 4), (nd j 6, .c, nd j 4), (nd j 4, .x, nd j 1),
   (nd j 7, .x, nd j 1), (nd j 8, .c, nd j 7), (nd j 7, .x, nd j 9),
   (nd j 9, .b, nd j 11), (nd j 9, .d, nd j 10), (nd j 12, .x, nd j 9),
   (nd j 13, .a, nd j 12), (nd j 14, .c, nd j 12), (nd j 12, .x, nd j 15),
   (nd j 15, .b, nd j 16), (32 * v + 1, .x, nd j 15)]

/-- The edges that are kept: no self-loop, both endpoints declared. -/
def goodEdges (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter fun e =>
    decide (e.1 ≠ e.2) && decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices)

/-- The facts of the encoding (with repetitions). -/
def gadgetFacts (G : Graph) : List Fact :=
  (goodEdges G).zipIdx.flatMap fun e => gadget e.1.1 e.1.2 e.2

/-- A fixed no-instance's facts: a single `axb`-walk, with threshold `0`. -/
def badFacts : List Fact := [(0, .a, 1), (1, .x, 2), (2, .b, 3)]

/-- The facts of the output database. -/
def outFacts (x : VertexCoverInstance) : List Fact :=
  if x.k ≤ x.graph.vertices.toFinset.card then gadgetFacts x.graph else badFacts

/-- The output threshold. -/
def outK (x : VertexCoverInstance) : ℕ :=
  if x.k ≤ x.graph.vertices.toFinset.card then x.k + 4 * (goodEdges x.graph).length else 0

/-- The reduction. -/
def reduce (x : VertexCoverInstance) : Instance := ⟨(outFacts x).toFinset, outK x⟩

end Proof
