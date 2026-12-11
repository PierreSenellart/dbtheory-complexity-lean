import Spec
import CslibFrontier.Computability.Complexity.Problems.VertexCover

/-!
# The reduction from Vertex Cover to `k`-Minimal Sufficient Reason

Throughout, `c = (k - 1) / 2`. Coordinates of the constructed vectors:

* `[0, n)`: the distinct declared vertices of the graph (by position in `distinctVertices`);
* `[n, n + 3p)`: `p = n + 2` disjoint triangles;
* `[n + 3p, n')`: `2ℓ + 2` isolated coordinates, `n' = n + 3p + 2ℓ + 2`;
* `[n', n' + c + 1)`: the copy block `κ₀, …, κ_c`;
* `n' + c + 1`: the gate coordinate.
-/

open Cslib.Complexity

namespace Proof

/-- Number of distinct declared vertices. -/
def nV (x : VertexCoverInstance) : ℕ := x.graph.distinctVertices.length

/-- `min n ℓ`, computed from the binary target (it equals `ℓ` on guarded instances). -/
def lam (x : VertexCoverInstance) : ℕ :=
  Cslib.BitString.boundedBinaryValue (nV x) (Turing.MultiTapeTM.encNat x.k).reverse

/-- Number of triangle coordinates. -/
def nT (x : VertexCoverInstance) : ℕ := 3 * (nV x + 2)

/-- Number of isolated coordinates. -/
def nI (x : VertexCoverInstance) : ℕ := 2 * lam x + 2

/-- Number of vertex coordinates `n'`. -/
def nP (x : VertexCoverInstance) : ℕ := nV x + nT x + nI x

/-- A listed edge joining two distinct declared vertices. -/
def goodEdge (V : List ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 ∈ V) && decide (e.2 ∈ V) && !decide (e.1 = e.2)

/-- Vertex-part vectors of the graph edges. -/
def gVecs (x : VertexCoverInstance) : List (List Bool) :=
  (x.graph.edges.filter (goodEdge x.graph.distinctVertices)).map fun e =>
    x.graph.distinctVertices.map (fun w => decide (w = e.1) || decide (w = e.2)) ++
      List.replicate (nT x + nI x) false

/-- The coordinate pairs of the triangle edges. -/
def triPairs (x : VertexCoverInstance) : List (ℕ × ℕ) :=
  (List.range (nV x + 2)).flatMap fun i =>
    [(nV x + 3 * i, nV x + 3 * i + 1), (nV x + 3 * i + 1, nV x + 3 * i + 2),
      (nV x + 3 * i, nV x + 3 * i + 2)]

/-- The indicator vector of length `N` of two coordinates. -/
def pairVec (N : ℕ) (e : ℕ × ℕ) : List Bool :=
  (List.range N).map fun q => decide (q = e.1) || decide (q = e.2)

/-- Vertex-part vectors of the triangle edges. -/
def triVecs (x : VertexCoverInstance) : List (List Bool) :=
  (triPairs x).map (pairVec (nP x))

/-- Vertex-part vectors of all edges. -/
def coreVecs (x : VertexCoverInstance) : List (List Bool) := gVecs x ++ triVecs x

/-- The unit vector `κ_j` of the copy block. -/
def kVec (c j : ℕ) : List Bool := (List.range (c + 1)).map fun i => decide (i = j)

/-- The positive examples: `c + 1` copies of every edge, with the gate set. -/
def posList (c : ℕ) (x : VertexCoverInstance) : List (List Bool) :=
  (coreVecs x).flatMap fun y => (List.range (c + 1)).map fun j => y ++ kVec c j ++ [true]

/-- The `c + 1` negative examples. -/
def negList (c : ℕ) (x : VertexCoverInstance) : List (List Bool) :=
  List.replicate (nP x + c + 2) false ::
    (List.replicate (nP x) true ++ List.replicate (c + 2) false) ::
      (List.range (c - 1)).map fun h => List.replicate (nP x) true ++ kVec c (h + 1) ++ [false]

/-- The input vector: only the gate is set. -/
def xVec (c : ℕ) (x : VertexCoverInstance) : List Bool :=
  List.replicate (nP x + c + 1) false ++ [true]

/-- The constructed instance. -/
def inst (c : ℕ) (x : VertexCoverInstance) : Problem.Instance :=
  ⟨(posList c x).toFinset, (negList c x).toFinset, xVec c x, {nP x + c + 1}⟩

/-- The guard: the target is at most the number of distinct declared vertices. -/
def guard (x : VertexCoverInstance) : Bool := decide (lam x = x.k)

/-- A fixed no-instance (it has dimension `0`). -/
def badInst : Problem.Instance := ⟨∅, ∅, [], ∅⟩

end Proof
