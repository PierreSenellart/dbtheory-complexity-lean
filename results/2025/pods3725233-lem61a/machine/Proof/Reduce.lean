import Proof.Member

/-!
# The reduction from `VertexCover`

The paper reduces Hitting Set to the membership problem (proof of Lemma 6.1). We reduce from the
library's `VertexCover`, the special case of Hitting Set in which every set is an edge `{u, v}`.
For a graph with distinct declared vertices `v₀, …, v_{m-1}` and target `k ≤ m`, the variables
are the positions `0, …, m-1` and the extra variable `e* = m`, and the constraints are those of
the paper:
1. `(∅, {j})` with `δ̂ = 1/(k+1)` for every `j < m`;
2. `(S_e, [m+1])` with `δ̂ = 1` for every edge `e` between distinct declared vertices, where `S_e`
   is the set of positions of the endpoints of `e`;
3. `({m}, [m+1])` with `δ̂ = 1`.
(The paper uses `δ̂ = m` (the number of sets) for constraints 2 and 3; any value `≥ 1` works for
the first sentence of Lemma 6.1.) When `k > m` the instance is mapped to a fixed no-instance.
-/

namespace Proof

open Turing.MultiTapeTM Cslib.Complexity



/-- Edges between two distinct declared vertices. -/
def edgesOK (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter (fun e => decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) && !decide (e.1 = e.2))

theorem edgesOK_polyTime : ComputableInPolyTime edgesOK encGraph (encList (encPair encNat encNat)) := by
  unfold edgesOK; fun_prop

/-- Positions `0, …, m-1` of the distinct vertices, in binary. -/
def idxs (G : Graph) : List ℕ := (List.range G.distinctVertices.length).map (fun j => j)

theorem idxs_polyTime : ComputableInPolyTime idxs encGraph (encList encNat) := by
  unfold idxs
  exact ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary |>.comp
    (ComputableInPolyTime.range.comp (by fun_prop))

/-- Positions of the endpoints of an edge. -/
def edgeSet (G : Graph) (e : ℕ × ℕ) : List ℕ :=
  ((List.range G.distinctVertices.length).filter
    (fun j => decide (G.distinctVertices.getD j 0 = e.1) || decide (G.distinctVertices.getD j 0 = e.2))).map (fun j => j)

theorem edgeSet_polyTime : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => edgeSet p.1 p.2) (encPair encGraph (encPair encNat encNat)) (encList encNat) := by
  unfold edgeSet
  have hl : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => List.range p.1.distinctVertices.length)
      (encPair encGraph (encPair encNat encNat)) (encList encUnary) :=
    ComputableInPolyTime.range.comp (by fun_prop)
  have ht : ComputableInPolyTime (fun q : (Graph × (ℕ × ℕ)) × ℕ =>
      decide (q.1.1.distinctVertices.getD q.2 0 = q.1.2.1) ||
        decide (q.1.1.distinctVertices.getD q.2 0 = q.1.2.2))
      (encPair (encPair encGraph (encPair encNat encNat)) encUnary) encBool := by
    fun_prop
  exact ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary |>.comp
    (ComputableInPolyTime.filterWithInput hl ht)




def nV (G : Graph) : ℕ := G.distinctVertices.length

theorem nV_polyTime : ComputableInPolyTime nV encGraph encNat := by
  unfold nV; fun_prop

def fullSet (G : Graph) : List ℕ := idxs G ++ [nV G]

theorem fullSet_polyTime : ComputableInPolyTime fullSet encGraph (encList encNat) := by
  unfold fullSet
  have := idxs_polyTime
  have := nV_polyTime
  fun_prop

def redDC (G : Graph) : List RawDC :=
  (idxs G).map (fun j => ([], [j])) ++
      (edgesOK G).map (fun e => (edgeSet G e, fullSet G)) ++ [([nV G], fullSet G)]

def redDelta (x : VertexCoverInstance) : List (ℕ × ℕ) :=
  (idxs x.graph).map (fun _ => (1, x.k + 1)) ++ (edgesOK x.graph).map (fun _ => (1, 1)) ++ [(1, 1)]

theorem redDC_polyTime : ComputableInPolyTime redDC encGraph (encList encRawDC) := by
  unfold redDC
  have := idxs_polyTime
  have := nV_polyTime
  have := fullSet_polyTime
  have := edgesOK_polyTime
  have := edgeSet_polyTime
  fun_prop

theorem redDelta_polyTime : ComputableInPolyTime redDelta encVertexCoverInstance
    (encList (encPair encNat encNat)) := by
  unfold redDelta
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph) encVertexCoverInstance
      encGraph := by fun_prop
  have h1 : ComputableInPolyTime
      (fun x : VertexCoverInstance => (idxs x.graph).map (fun _ => (1, x.k + 1)))
      encVertexCoverInstance (encList (encPair encNat encNat)) := by
    apply ComputableInPolyTime.mapWithInput (idxs_polyTime.comp hG)
    have hk : ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => p.1.k + 1)
        (encPair encVertexCoverInstance encNat) encNat :=
      ComputableInPolyTime.binary_add' (by fun_prop) (ComputableInPolyTime.const _)
    exact (ComputableInPolyTime.const 1).prod hk
  have h2 : ComputableInPolyTime
      (fun x : VertexCoverInstance => (edgesOK x.graph).map (fun _ => ((1 : ℕ), (1 : ℕ))))
      encVertexCoverInstance (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.const _)).comp (edgesOK_polyTime.comp hG)
  have h3 := ComputableInPolyTime.listAppend (encPair encNat encNat)
  exact h3.comp (h3.comp (h1.prod h2) |>.prod (ComputableInPolyTime.const _))

def redRaw (x : VertexCoverInstance) : Raw :=
  if decide (x.k ≤ nV x.graph) then (nV x.graph + 1, redDC x.graph, redDelta x) else (0, [], [])

theorem redRaw_polyTime : ComputableInPolyTime redRaw encVertexCoverInstance encRaw := by
  unfold redRaw
  have := nV_polyTime
  have := redDC_polyTime
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph) encVertexCoverInstance
      encGraph := by fun_prop
  have hc : ComputableInPolyTime (fun x : VertexCoverInstance => decide (x.k ≤ nV x.graph))
      encVertexCoverInstance encBool :=
    ComputableInPolyTime.binary_le' (by fun_prop) (nV_polyTime.comp hG)
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance => nV x.graph + 1)
      encVertexCoverInstance encNat :=
    ComputableInPolyTime.binary_add' (nV_polyTime.comp hG) (ComputableInPolyTime.const _)
  exact ComputableInPolyTime.ite' hc
    (hn.prod ((redDC_polyTime.comp hG).prod redDelta_polyTime))
    (ComputableInPolyTime.const _)



/-! ### The reduction on instances -/

/-- The constraints of the reduced instance, each with its entry of `δ̂`. -/
def T (x : VertexCoverInstance) : List (Problem.DegreeConstraint × (ℕ × ℕ)) :=
  (List.range (nV x.graph)).map (fun j => (⟨∅, {j}⟩, (1, x.k + 1))) ++
  (edgesOK x.graph).map
    (fun e => (⟨(edgeSet x.graph e).toFinset, Finset.range (nV x.graph + 1)⟩, (1, 1))) ++
  [nV x.graph].map (fun z => (⟨{z}, Finset.range (nV x.graph + 1)⟩, (1, 1)))

/-- The reduction. -/
def red (x : VertexCoverInstance) : Problem.Instance :=
  if decide (x.k ≤ nV x.graph) then
    ⟨nV x.graph + 1, (T x).map Prod.fst, (T x).map Prod.snd⟩
  else ⟨0, [], []⟩

theorem finsetToList_toFinset {l : List ℕ} (h : l.Pairwise (· < ·)) :
    Spec.finsetToList l.toFinset = l :=
  (List.toFinset_sort (· ≤ ·) (h.imp fun h => ne_of_lt h)).2 (h.imp le_of_lt)

theorem idxs_eq (G : Graph) : idxs G = List.range (nV G) := by simp [idxs, nV]

theorem fullSet_eq (G : Graph) : fullSet G = List.range (nV G + 1) := by
  simp [fullSet, idxs_eq, List.range_succ]

theorem edgeSet_eq (G : Graph) (e : ℕ × ℕ) : edgeSet G e = (List.range (nV G)).filter
    (fun j => decide (G.distinctVertices.getD j 0 = e.1) ||
      decide (G.distinctVertices.getD j 0 = e.2)) := by
  simp [edgeSet, nV]

theorem mem_edgeSet {G : Graph} {e : ℕ × ℕ} {j : ℕ} : j ∈ edgeSet G e ↔
    j < nV G ∧ (G.distinctVertices.getD j 0 = e.1 ∨ G.distinctVertices.getD j 0 = e.2) := by
  simp [edgeSet_eq]

theorem finsetToList_edgeSet (G : Graph) (e : ℕ × ℕ) :
    Spec.finsetToList (edgeSet G e).toFinset = edgeSet G e := by
  apply finsetToList_toFinset
  rw [edgeSet_eq]
  exact (List.pairwise_lt_range).filter _

theorem finsetToList_empty : Spec.finsetToList ∅ = [] := Finset.sort_empty _

theorem finsetToList_singleton (a : ℕ) : Spec.finsetToList {a} = [a] := Finset.sort_singleton _ _

theorem finsetToList_range (n : ℕ) : Spec.finsetToList (Finset.range n) = List.range n :=
  Finset.sort_range n

theorem redRaw_eq (x : VertexCoverInstance) : redRaw x = toRaw (red x) := by
  by_cases hk : x.k ≤ nV x.graph
  · simp only [redRaw, red, hk, decide_true, ite_true, toRaw]
    simp only [redDC, redDelta, T, List.map_append, List.map_map, Function.comp_def, toRawDC,
      finsetToList_empty, finsetToList_singleton, finsetToList_range, finsetToList_edgeSet,
      idxs_eq, fullSet_eq, List.map_cons, List.map_nil]
  · simp [redRaw, red, hk, toRaw]

theorem red_polyTime : ComputableInPolyTime red encVertexCoverInstance Spec.enc :=
  transfer id (fun _ => rfl) (fun x => by rw [enc_eq, ← redRaw_eq]; rfl) redRaw_polyTime

end Proof
