import Proof.Graph

open Finset Cslib.Complexity

namespace ProofCore

/-- `h = (k + 1) / 2`. -/
def hOf (q : Problem.Param) : ℕ := (q.1 + 1) / 2

theorem hOf_spec (q : Problem.Param) : q.1 = 2 * hOf q - 1 ∧ 2 ≤ hOf q := by
  obtain ⟨⟨m, hm⟩, h3⟩ := q.2
  unfold hOf
  omega

/-- A fixed no-instance (not well formed). -/
def noInst : Problem.Instance := ⟨∅, ∅, [], ∅⟩

/-- A fixed yes-instance: all components fixed. -/
def yesInst (k : ℕ) : Problem.Instance :=
  ⟨((List.range k).map (unitVec k)).toFinset, ∅, List.replicate k false, Finset.Icc 1 k⟩

theorem not_isYes_noInst (q : Problem.Param) : ¬ Problem.IsYes q noInst := by
  rintro ⟨⟨h, -⟩, -⟩
  simp [noInst] at h

theorem isYes_yesInst (q : Problem.Param) : Problem.IsYes q (yesInst q.1) := by
  have hk3 := q.2.2
  refine ⟨⟨by simp [yesInst]; omega, fun v hv => ?_, by simp [yesInst], fun i hi => ?_, ?_⟩, ?_⟩
  · simp only [yesInst, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨i, -, rfl⟩ := hv
    simp [unitVec, yesInst]
  · simp only [yesInst, Finset.mem_Icc] at hi; simpa [yesInst] using hi
  · simp only [yesInst, Finset.union_empty]
    rw [List.toFinset_card_of_nodup]
    · simp
    · refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j _ heq
      exact unitVec_inj (List.mem_range.1 hi) heq
  · intro y hy hfix
    have : (yesInst q.1).x = y := by
      apply List.ext_getElem? 
      intro m
      by_cases hm : m < q.1
      · have := hfix (m + 1) (by simp [yesInst]; omega)
        simpa using this
      · simp only [yesInst, List.length_replicate] at hy
        rw [List.getElem?_eq_none (by simp [yesInst]; omega),
          List.getElem?_eq_none (by omega)]
    rw [this]

/-- Whether the graph has an edge between declared vertices. -/
def hasEdge (G : Graph) : Bool :=
  G.distinctVertices.any fun u => G.distinctVertices.any fun v => G.adjBool u v

theorem hasEdge_iff (G : Graph) : hasEdge G = true ↔
    ∃ u ∈ G.vertices, ∃ v ∈ G.vertices, G.toSimpleGraph.Adj u v := by
  simp [hasEdge, Graph.mem_distinctVertices]

/-- The reduction from Vertex Cover to the complement of `k`-Check Sufficient Reason. -/
def reduce (q : Problem.Param) (x : VertexCoverInstance) : Problem.Instance :=
  if min x.k x.graph.distinctVertices.length ≠ x.k then yesInst q.1
  else if x.graph.distinctVertices.length < min x.k x.graph.distinctVertices.length + 2 then
    noInst
  else if min x.k x.graph.distinctVertices.length = 0 then
    (if hasEdge x.graph then yesInst q.1 else noInst)
  else
    mainInst (yAll x.graph (x.graph.distinctVertices.length -
        2 * min x.k x.graph.distinctVertices.length))
      (x.graph.distinctVertices.length + (x.graph.distinctVertices.length -
        2 * min x.k x.graph.distinctVertices.length))
      (min x.k x.graph.distinctVertices.length + (x.graph.distinctVertices.length -
        2 * min x.k x.graph.distinctVertices.length))
      (hOf q)

theorem reduce_correct (q : Problem.Param) (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ ¬ Problem.IsYes q (reduce q x) := by
  obtain ⟨G, K⟩ := x
  have hn := Graph.length_distinctVertices G
  simp only [reduce]
  by_cases h1 : min K G.distinctVertices.length ≠ K
  · rw [ite_eq_left h1]
    refine iff_of_false ?_ (not_not.2 (isYes_yesInst q))
    rw [mem_VertexCover_iff_exists_card_le_mk]
    rintro ⟨hk, -⟩
    omega
  rw [ite_eq_right h1]
  rw [not_not] at h1
  rw [h1]
  by_cases h2 : G.distinctVertices.length < K + 2
  · rw [ite_eq_left h2]
    refine iff_of_true ?_ (not_isYes_noInst q)
    rw [mem_VertexCover_iff_exists_card_le_mk]
    refine ⟨by omega, ?_⟩
    obtain ⟨S, hSV, hSc⟩ := Finset.exists_subset_card_eq (s := G.vertices.toFinset) (n := K)
      (by omega)
    refine ⟨S, fun v hv => List.mem_toFinset.1 (hSV hv), fun u hu v hv hadj => ?_, hSc.le⟩
    by_contra hc
    rw [not_or] at hc
    have hsub : {u, v} ⊆ G.vertices.toFinset \ S := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 hu, hc.1⟩
      · rw [Finset.mem_singleton.1 hw]
        exact Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 hv, hc.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (Cslib.Complexity.Graph.toSimpleGraph_adj.1 hadj).1,
      Finset.card_sdiff_of_subset hSV] at this
    omega
  rw [ite_eq_right h2]
  by_cases h3 : K = 0
  · rw [ite_eq_left h3]
    subst h3
    rw [mem_VertexCover_iff_exists_card_le_mk]
    by_cases he : hasEdge G = true
    · rw [ite_eq_left he]
      refine iff_of_false ?_ (not_not.2 (isYes_yesInst q))
      rintro ⟨-, S, -, hS, hSc⟩
      obtain ⟨u, hu, v, hv, hadj⟩ := (hasEdge_iff G).1 he
      rw [Nat.le_zero, Finset.card_eq_zero] at hSc
      subst hSc
      simpa using hS u hu v hv hadj
    · rw [ite_eq_right he]
      refine iff_of_true ⟨Nat.zero_le _, ∅, by simp, fun u hu v hv hadj => ?_, by simp⟩
        (not_isYes_noInst q)
      exact absurd ((hasEdge_iff G).2 ⟨u, hu, v, hv, hadj⟩) he
  rw [ite_eq_right h3]
  obtain ⟨hk, hh⟩ := hOf_spec q
  rw [graph_equiv G K (by omega) (by omega)]
  exact (core q hk hh (by omega) (by omega) (edgeVecs_yAll G _)).symm

end ProofCore
