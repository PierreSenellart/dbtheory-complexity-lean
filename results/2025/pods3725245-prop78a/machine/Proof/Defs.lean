import Spec
import CslibFrontier.Computability.Complexity.Problems.VertexCover

/-!
# The reduction from vertex cover to `RES_set(abcd|be|ef)`

Facts are produced as triples `(u, letterIndex x, v)` already in lexicographic order.
Nodes: vertex position `p` gives `s_p = 2p`, `t_p = 2p+1`; the gadget of the `j`-th edge
uses nodes `B j + r` (`r = 0..10`, gadget node `r+1` of Figure 15), `B j = 2N + 11 j`.
-/

namespace Red

/-- Base node of the gadget of edge number `j`. -/
def base (N j : ℕ) : ℕ := 2 * N + 11 * j

/-- The internal facts of the gadget with base node `B` (Figure 15 of the paper, nodes `1..11`
numbered `B..B+10`). -/
def gadgetOf (B : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(B, 2, B + 1), (B, 4, B + 3),
   (B + 1, 3, B + 2), (B + 3, 5, B + 4),
   (B + 5, 0, B + 6), (B + 6, 1, B + 7),
   (B + 7, 2, B + 8), (B + 7, 4, B + 3),
   (B + 8, 3, B + 9), (B + 10, 2, B + 8)]

/-- The `b`-facts from `t_p` into gadget number `j`. -/
def linkFacts (N : ℕ) (P : List (ℕ × ℕ)) (p j : ℕ) : List (ℕ × ℕ × ℕ) :=
  (if (P.getD j (0, 0)).1 == p then [(2 * p + 1, 1, base N j)] else []) ++
    (if (P.getD j (0, 0)).2 == p then [(2 * p + 1, 1, base N j + 10)] else [])

/-- The facts with tail `s_p` or `t_p`. -/
def vertexBlock (N : ℕ) (P : List (ℕ × ℕ)) (p : ℕ) : List (ℕ × ℕ × ℕ) :=
  (2 * p, 0, 2 * p + 1) :: (List.range P.length).flatMap (linkFacts N P p)

/-- All facts, as triples, in lexicographic order. -/
def triples (N : ℕ) (P : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (List.range N).flatMap (vertexBlock N P) ++
    (List.range P.length).flatMap (fun j => gadgetOf (base N j))

open Cslib.Complexity

/-- Edge list of the index graph: the declared non-loop edges, as positions. -/
def posEdges (G : Graph) : List (ℕ × ℕ) :=
  (VertexCover.uncoveredEdges G []).map (fun e => (G.vertices.idxOf e.1, G.vertices.idxOf e.2))

/-- The output of the reduction, as triples and budget. -/
def out (x : VertexCoverInstance) : List (ℕ × ℕ × ℕ) × ℕ :=
  if x.k ≤ x.graph.vertices.toFinset.card then
    (triples x.graph.vertices.length (posEdges x.graph), x.k + 3 * (posEdges x.graph).length)
  else ([(0, 1, 1), (1, 4, 2)], 0)

end Red
