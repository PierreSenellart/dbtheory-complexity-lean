import Proof.Sort
import CslibFrontier.Computability.Complexity.Problems.VertexCover

/-!
# The reduction from Vertex Cover

Composite of the two reductions of the paper (partial vertex cover → `p`-BMCF → counterfactual
explanation), done directly. Coordinates are split into four blocks: the vertices (`nV`), two
coordinates for a forced edge, a block of length `M = 2 nV + p + 4` carrying `p` heavy positive
"dummy" points, and `p + 1` coordinates carrying the negative unit vectors.
-/

open Turing.MultiTapeTM Cslib.Complexity

namespace Proof

/-- The vector of length `N` whose `i`-th entry is `P i`. -/
def ind (N : ℕ) (P : ℕ → Bool) : List Bool := (List.range N).map P

def edgeP (vs : List ℕ) (u v i : ℕ) : Bool :=
  decide (i < vs.length) && (decide (vs.getD i 0 = u) || decide (vs.getD i 0 = v))

def forcedP (nV i : ℕ) : Bool := decide (i = nV) || decide (i = nV + 1)

def dummyP (nV M t i : ℕ) : Bool :=
  decide (nV + 2 ≤ i) && decide (i < nV + 2 + M) && decide (i ≠ nV + 2 + t)

def negP (nV M j i : ℕ) : Bool := decide (i = nV + 2 + M + j)

/-- Whether an edge joins two distinct declared vertices. -/
def goodEdge (G : Graph) (e : ℕ × ℕ) : Bool :=
  decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) && decide (e.1 ≠ e.2)

def blockM (p nV : ℕ) : ℕ := 2 * nV + p + 4

def dim (p nV : ℕ) : ℕ := nV + 2 + blockM p nV + p + 1

/-- The constructed instance, for `k = 2p+1`. -/
def build (p : ℕ) (x : VertexCoverInstance) : Problem.Instance where
  Splus := ((x.graph.edges.filter (goodEdge x.graph)).map
        (fun e => ind (dim p x.graph.distinctVertices.length)
          (edgeP x.graph.distinctVertices e.1 e.2)) ++
      ind (dim p x.graph.distinctVertices.length)
        (forcedP x.graph.distinctVertices.length) ::
      (List.range p).map (fun t => ind (dim p x.graph.distinctVertices.length)
        (dummyP x.graph.distinctVertices.length
          (blockM p x.graph.distinctVertices.length) t))).toFinset
  Sminus := ((List.range (p + 1)).map (fun j => ind (dim p x.graph.distinctVertices.length)
        (negP x.graph.distinctVertices.length
          (blockM p x.graph.distinctVertices.length) j))).toFinset
  x := List.replicate (dim p x.graph.distinctVertices.length) true
  ellNum := x.k + 1
  ellDen := 1

/-- A fixed no-instance (it has dimension `0`). -/
def noInst : Problem.Instance := ⟨∅, ∅, [], 1, 1⟩

/-- The reduction, for `k = 2p+1`. -/
def red (p : ℕ) (x : VertexCoverInstance) : Problem.Instance :=
  if x.k ≤ x.graph.distinctVertices.length then build p x else noInst

section PolyTime

variable {α : Type} {enc : α ↪ List Bool}

theorem nV_polyTime :
    ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := by
  fun_prop

theorem guard_polyTime :
    ComputableInPolyTime (fun x : VertexCoverInstance => decide (x.k ≤ x.graph.distinctVertices.length))
      encVertexCoverInstance encBool := by
  fun_prop

theorem ind_polyTime {N : α → ℕ} {P : α → ℕ → Bool}
    (hN : ComputableInPolyTime N enc encUnary)
    (hP : ComputableInPolyTime (fun q : α × ℕ => P q.1 q.2) (encPair enc encUnary) encBool) :
    ComputableInPolyTime (fun a => ind (N a) (P a)) enc encBits :=
  ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hN) hP

open ComputableInPolyTime in
theorem blockM_polyTime (p : ℕ) {nV : α → ℕ} (h : ComputableInPolyTime nV enc encUnary) :
    ComputableInPolyTime (fun a => blockM p (nV a)) enc encUnary := by
  unfold blockM
  exact unary_add' (unary_add' (unary_mul' (const 2) h) (const p)) (const 4)

open ComputableInPolyTime in
theorem dim_polyTime (p : ℕ) {nV : α → ℕ} (h : ComputableInPolyTime nV enc encUnary) :
    ComputableInPolyTime (fun a => dim p (nV a)) enc encUnary := by
  unfold dim
  exact unary_add' (unary_add' (unary_add' (unary_add' h (const 2)) (blockM_polyTime p h))
    (const p)) (const 1)

open ComputableInPolyTime in
theorem forced_polyTime (p : ℕ) {nV : α → ℕ} (h : ComputableInPolyTime nV enc encUnary) :
    ComputableInPolyTime (fun a => ind (dim p (nV a)) (forcedP (nV a))) enc encBits := by
  refine ind_polyTime (dim_polyTime p h) ?_
  unfold forcedP
  have hn : ComputableInPolyTime (fun q : α × ℕ => nV q.1) (encPair enc encUnary) encUnary :=
    h.comp (fst _ _)
  have hi : ComputableInPolyTime (fun q : α × ℕ => q.2) (encPair enc encUnary) encUnary :=
    snd _ _
  exact bool_or' (decide_eq' hi hn) (decide_eq' hi (unary_add' hn (const 1)))

open ComputableInPolyTime in
theorem dummy_polyTime (p t : ℕ) {nV : α → ℕ} (h : ComputableInPolyTime nV enc encUnary) :
    ComputableInPolyTime (fun a => ind (dim p (nV a)) (dummyP (nV a) (blockM p (nV a)) t))
      enc encBits := by
  refine ind_polyTime (dim_polyTime p h) ?_
  unfold dummyP
  have hn : ComputableInPolyTime (fun q : α × ℕ => nV q.1) (encPair enc encUnary) encUnary :=
    h.comp (fst _ _)
  have hi : ComputableInPolyTime (fun q : α × ℕ => q.2) (encPair enc encUnary) encUnary :=
    snd _ _
  have hM : ComputableInPolyTime (fun q : α × ℕ => blockM p (nV q.1)) (encPair enc encUnary)
      encUnary := blockM_polyTime p hn
  exact bool_and' (bool_and' (unary_le' (unary_add' hn (const 2)) hi)
    (unary_lt' hi (unary_add' (unary_add' hn (const 2)) hM)))
    (decide_ne hi (unary_add' (unary_add' hn (const 2)) (const t)))

open ComputableInPolyTime in
theorem neg_polyTime (p t : ℕ) {nV : α → ℕ} (h : ComputableInPolyTime nV enc encUnary) :
    ComputableInPolyTime (fun a => ind (dim p (nV a)) (negP (nV a) (blockM p (nV a)) t))
      enc encBits := by
  refine ind_polyTime (dim_polyTime p h) ?_
  unfold negP
  have hn : ComputableInPolyTime (fun q : α × ℕ => nV q.1) (encPair enc encUnary) encUnary :=
    h.comp (fst _ _)
  have hi : ComputableInPolyTime (fun q : α × ℕ => q.2) (encPair enc encUnary) encUnary :=
    snd _ _
  have hM : ComputableInPolyTime (fun q : α × ℕ => blockM p (nV q.1)) (encPair enc encUnary)
      encUnary := blockM_polyTime p hn
  exact decide_eq' hi (unary_add' (unary_add' (unary_add' hn (const 2)) hM) (const t))

theorem edge_polyTime (p : ℕ) :
    ComputableInPolyTime (fun a : VertexCoverInstance × (ℕ × ℕ) =>
      ind (dim p a.1.graph.distinctVertices.length) (edgeP a.1.graph.distinctVertices a.2.1 a.2.2))
      (encPair encVertexCoverInstance (encPair encNat encNat)) encBits := by
  refine ind_polyTime (dim_polyTime p (by fun_prop)) ?_
  unfold edgeP
  fun_prop

open ComputableInPolyTime in
theorem red_polyTime (p : ℕ) :
    ComputableInPolyTime (red p) encVertexCoverInstance Spec.enc := by
  have heq : red p = fun x =>
      if decide (x.k ≤ x.graph.distinctVertices.length) = true then build p x else noInst := by
    funext x
    simp only [red, decide_eq_true_eq]
  rw [heq]
  have hn := nV_polyTime
  have hedges : ComputableInPolyTime (fun x : VertexCoverInstance =>
      (x.graph.edges.filter (goodEdge x.graph)).map
          (fun e => ind (dim p x.graph.distinctVertices.length)
            (edgeP x.graph.distinctVertices e.1 e.2)))
      encVertexCoverInstance (encList encBits) := by
    refine mapWithInput ?_ (edge_polyTime p)
    unfold goodEdge
    fun_prop
  have hdummies : ComputableInPolyTime (fun x : VertexCoverInstance =>
      (List.range p).map (fun t => ind (dim p x.graph.distinctVertices.length)
          (dummyP x.graph.distinctVertices.length
            (blockM p x.graph.distinctVertices.length) t)))
      encVertexCoverInstance (encList encBits) :=
    mapConst _ fun t _ => dummy_polyTime p t hn
  have hnegs : ComputableInPolyTime (fun x : VertexCoverInstance =>
      (List.range (p + 1)).map (fun j => ind (dim p x.graph.distinctVertices.length)
          (negP x.graph.distinctVertices.length
            (blockM p x.graph.distinctVertices.length) j)))
      encVertexCoverInstance (encList encBits) :=
    mapConst _ fun t _ => neg_polyTime p t hn
  refine ComputableInPolyTime.ite guard_polyTime ?_ (const _)
  unfold build
  refine Spec.enc_mk_polyTime ?_ ?_ ?_ ?_ ?_
  · exact toFinset_polyTime' (listAppend' hedges (cons' (forced_polyTime p hn) hdummies))
  · exact toFinset_polyTime' hnegs
  · exact (bitsReplicate true).comp (dim_polyTime p hn)
  · fun_prop
  · exact const 1

end PolyTime

end Proof
