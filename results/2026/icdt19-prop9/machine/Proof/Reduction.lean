import Proof.Verifier
import CslibFrontier.Computability.Complexity.Problems.VertexCover

/-!
# The reduction from Vertex Cover (Appendix B of the paper)

Nodes: source `0`, sink `1`, a node `idx u + 2` for each (distinct, declared) vertex `u`, and a
node `n + 2 + j` for the `j`-th edge (with distinct declared endpoints) of the graph. Edges: a unit
edge from the source to every edge node, infinite edges from the edge node of `(u, v)` to the
nodes of `u` and `v`, and infinite edges from every vertex node to the sink. The bound is
`m + k`. When `k` exceeds the number of vertices, the source and sink coincide, so that the
instance is a no-instance, as is the Vertex Cover instance.
-/

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

namespace MNMF

/-- The distinct declared vertices. -/
def vV (x : VertexCoverInstance) : List ℕ := x.graph.distinctVertices
/-- The edges between distinct declared vertices. -/
def vE (x : VertexCoverInstance) : List (ℕ × ℕ) := VertexCover.uncoveredEdges x.graph []

def blk1 (x : VertexCoverInstance) : List Problem.Edge :=
  (vE x).zipIdx.map (fun p => ((0 : ℕ), (vV x).length + 2 + p.2, (some 1 : Option ℕ)))
def blk2 (x : VertexCoverInstance) : List Problem.Edge :=
  (vE x).zipIdx.map (fun p => ((vV x).length + 2 + p.2, (vV x).idxOf p.1.1 + 2, (none : Option ℕ)))
def blk3 (x : VertexCoverInstance) : List Problem.Edge :=
  (vE x).zipIdx.map (fun p => ((vV x).length + 2 + p.2, (vV x).idxOf p.1.2 + 2, (none : Option ℕ)))
def blk4 (x : VertexCoverInstance) : List Problem.Edge :=
  (List.range (vV x).length).map (fun i => (i + 2, (1 : ℕ), (none : Option ℕ)))

/-- The reduction. -/
def netOf (x : VertexCoverInstance) : Problem.Instance where
  numNodes := (vV x).length + (vE x).length + 2
  edges := blk1 x ++ blk2 x ++ blk3 x ++ blk4 x
  source := 0
  sink := if x.k ≤ (vV x).length then 1 else 0
  κ := (vE x).length + x.k

section Certificates

attribute [local fun_prop] Spec.enc_numNodes_polyTime
  Spec.enc_source_polyTime Spec.enc_sink_polyTime Spec.enc_κ_polyTime

set_option maxHeartbeats 4000000 in
theorem netOf_pt : ComputableInPolyTime netOf encVertexCoverInstance Spec.enc := by
  have h0 : ComputableInPolyTime (fun x : VertexCoverInstance =>
      (vV x).length + (vE x).length + 2) encVertexCoverInstance encUnary := by
    unfold vV vE; fun_prop
  have h1 : ComputableInPolyTime blk1 encVertexCoverInstance (encList encE) := by
    unfold blk1 vV vE; fun_prop
  have h2 : ComputableInPolyTime blk2 encVertexCoverInstance (encList encE) := by
    unfold blk2 vV vE; fun_prop
  have h3 : ComputableInPolyTime blk3 encVertexCoverInstance (encList encE) := by
    unfold blk3 vV vE; fun_prop
  have h4 : ComputableInPolyTime blk4 encVertexCoverInstance (encList encE) := by
    unfold blk4 vV; fun_prop
  have h5 : ComputableInPolyTime (fun x : VertexCoverInstance =>
      if x.k ≤ (vV x).length then 1 else 0) encVertexCoverInstance encNat := by
    unfold vV; fun_prop
  have h6 : ComputableInPolyTime (fun x : VertexCoverInstance => (vE x).length + x.k)
      encVertexCoverInstance encNat := by
    unfold vE; fun_prop
  have h7 : ComputableInPolyTime (fun x : VertexCoverInstance => (0 : ℕ))
      encVertexCoverInstance encNat := by fun_prop
  have h8 : ComputableInPolyTime (fun x => blk1 x ++ blk2 x ++ blk3 x ++ blk4 x)
      encVertexCoverInstance (encList encE) := by
    fun_prop
  exact Spec.enc_mk_polyTime h0 h8 h7 h5 h6

end Certificates

end MNMF
