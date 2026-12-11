import Proof.RedFlow

/-! # Correctness of the reduction from Vertex Cover -/

open Finset Cslib.Complexity

namespace MNMF
open Problem

variable {x : VertexCoverInstance}

theorem nV_eq : (vV x).length = x.graph.vertices.toFinset.card := Graph.length_distinctVertices _

theorem mem_vV {u : ℕ} : u ∈ vV x ↔ u ∈ x.graph.vertices := Graph.mem_distinctVertices

/-- Extension of a flow to all natural indices. -/
noncomputable def ext (I : Instance) (f : Flow I) (j : ℕ) : ℝ :=
  if h : j < I.edges.length then f ⟨j, h⟩ else 0

theorem ext_spec (I : Instance) (f : Flow I) : ∀ i : Fin I.edges.length, f i = ext I f i :=
  fun i => by simp [ext, i.2]

theorem ext_le_one {f : Flow (netOf x)} (hf : IsFlow (netOf x) f) {j : ℕ}
    (hj : j < (vE x).length) : ext _ f j ≤ 1 := by
  have hl : j < (netOf x).edges.length := by rw [len_edges]; omega
  simp only [ext, hl, dif_pos]
  have := hf.2.1 ⟨j, hl⟩ 1 (by rw [← getD_eq_get]; exact congrArg (fun e => e.2.2) (getD_b1 x hj))
  simpa using this

theorem sink_eq (hk : x.k ≤ (vV x).length) : (netOf x).sink = 1 := by simp [netOf, hk]

/-- **Vertex cover to flow.** -/
theorem yes_of_cover (hx : x ∈ VertexCover) : IsYes (netOf x) := by
  classical
  obtain ⟨hk, S, hSV, hS, hcard⟩ := mem_VertexCover_iff_exists_card_le.1 hx
  rw [← nV_eq] at hk
  have hW := netOf_wf x hk
  have hf := flowOf_isFlow x (fun j => uu x j ∈ S) hk
  have hφ : ∀ i, flowOf x (fun j => uu x j ∈ S) i = phi x (fun j => uu x j ∈ S) i := fun _ => rfl
  refine ⟨hW, flowOf x (fun j => uu x j ∈ S), ⟨hf, fun g hg => ?_⟩, ?_⟩
  · rw [value_flowOf, value_eq g (ext _ g) (ext_spec _ g)]
    calc ∑ j ∈ range (vE x).length, ext _ g j ≤ ∑ j ∈ range (vE x).length, (1 : ℝ) :=
          sum_le_sum fun j hj => ext_le_one hg (mem_range.1 hj)
      _ = (vE x).length := by simp
  · refine ⟨(range (vE x).length).image (fun j => (vV x).length + 2 + j) ∪
      S.image (fun u => idx x u + 2), ?_, ?_⟩
    · calc _ ≤ ((range (vE x).length).image (fun j => (vV x).length + 2 + j)).card +
            (S.image (fun u => idx x u + 2)).card := card_union_le _ _
        _ ≤ (vE x).length + S.card :=
            add_le_add (card_image_le.trans (by simp)) card_image_le
        _ ≤ (netOf x).κ := by simp only [netOf]; omega
    · intro v hv hact
      by_cases hv0 : v = 0
      · subst hv0; have := hact.1; rw [inflow_source _ _ hφ] at this; exact absurd this (lt_irrefl 0)
      by_cases hv1 : v = 1
      · subst hv1; have := hact.2; rw [outflow_one _ _ hφ] at this; exact absurd this (lt_irrefl 0)
      simp only [netOf] at hv
      rw [mem_union]
      by_cases hvn : v < (vV x).length + 2
      · obtain ⟨i0, rfl⟩ : ∃ i0, v = i0 + 2 := ⟨v - 2, by omega⟩
        have hi0 : i0 < (vV x).length := by omega
        right
        have hin := hact.1
        rw [inflow_vtx _ _ hφ hi0] at hin
        by_contra hnot
        simp only [mem_image, not_exists, not_and] at hnot
        have h1 : (∑ j ∈ range (vE x).length, if idx x (uu x j) = i0 then
            phi x (fun j => uu x j ∈ S) ((vE x).length + j) else 0) = 0 := by
          refine sum_eq_zero fun j hj => ?_
          rw [phi_b2 x _ (mem_range.1 hj)]
          by_cases h1 : idx x (uu x j) = i0
          · by_cases h2 : uu x j ∈ S
            · exact absurd (by rw [h1]) (hnot _ h2)
            · simp [h2]
          · simp [h1]
        have h2 : (∑ j ∈ range (vE x).length, if idx x (ww x j) = i0 then
            phi x (fun j => uu x j ∈ S) ((vE x).length + (vE x).length + j) else 0) = 0 := by
          refine sum_eq_zero fun j hj => ?_
          rw [phi_b3 x _ (mem_range.1 hj)]
          by_cases h1 : idx x (ww x j) = i0
          · by_cases h2 : uu x j ∈ S
            · simp [h2]
            · obtain ⟨hu, hw, hne, he⟩ := vE_mem x (mem_range.1 hj)
              have := hS _ (mem_vV.1 hu) _ (mem_vV.1 hw)
                (Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨hne, Or.inl he⟩)
              have hwS : ww x j ∈ S := this.resolve_left h2
              exact absurd (by rw [h1]) (hnot _ hwS)
          · simp [h1]
        rw [h1, h2] at hin
        norm_num at hin
      · left
        rw [mem_image]
        exact ⟨v - ((vV x).length + 2), mem_range.2 (by omega), by omega⟩

/-- **Flow to vertex cover.** -/
theorem cover_of_yes (hY : IsYes (netOf x)) : x ∈ VertexCover := by
  classical
  obtain ⟨hW, f, ⟨hf, hfmax⟩, A, hA, hAct⟩ := hY
  have hk : x.k ≤ (vV x).length := by
    by_contra h
    exact hW.2.2.1 (by simp [netOf, h])
  have hφ := ext_spec _ f
  have hval : ((vE x).length : ℝ) ≤ ∑ j ∈ range (vE x).length, ext _ f j := by
    rw [← value_eq f _ hφ, ← value_flowOf x (fun _ => True)]
    exact hfmax _ (flowOf_isFlow x _ hk)
  have hone : ∀ j < (vE x).length, ext _ f j = 1 := by
    have hnn : ∀ j ∈ range (vE x).length, 0 ≤ 1 - ext _ f j :=
      fun j hj => by linarith [ext_le_one hf (mem_range.1 hj)]
    have h1 : ∑ j ∈ range (vE x).length, (1 - ext _ f j) = 0 := by
      apply le_antisymm
      · rw [sum_sub_distrib]; simp; linarith
      · exact sum_nonneg hnn
    intro j hj
    have := (sum_eq_zero_iff_of_nonneg hnn).1 h1 j (mem_range.2 hj)
    linarith
  have hN : (netOf x).numNodes = (vV x).length + (vE x).length + 2 := rfl
  have hcons : ∀ v < (netOf x).numNodes, v ≠ 0 → v ≠ 1 →
      inflow (netOf x) f v = outflow (netOf x) f v :=
    fun v hv h0 h1 => hf.2.2 v hv h0 (by rw [sink_eq hk]; exact h1)
  have hgad : ∀ j < (vE x).length,
      ext _ f ((vE x).length + j) + ext _ f ((vE x).length + (vE x).length + j) = 1 := by
    intro j hj
    rw [← outflow_edge f _ hφ hj, ← hcons _ (by omega) (by omega) (by omega),
      inflow_edge f _ hφ hj, hone j hj]
  have hedgeA : ∀ j < (vE x).length, (vV x).length + 2 + j ∈ A := by
    intro j hj
    have hin : 0 < inflow (netOf x) f ((vV x).length + 2 + j) := by
      rw [inflow_edge f _ hφ hj, hone j hj]; norm_num
    exact hAct _ (by omega) ⟨hin, by rwa [← hcons _ (by omega) (by omega) (by omega)]⟩
  have hvtxA : ∀ i0 < (vV x).length, 0 < inflow (netOf x) f (i0 + 2) → i0 + 2 ∈ A :=
    fun i0 hi0 hpos => hAct _ (by omega)
      ⟨hpos, by rwa [← hcons _ (by omega) (by omega) (by omega)]⟩
  set C := (vV x).toFinset.filter (fun u => idx x u + 2 ∈ A) with hC
  have key : ∀ a b, (a, b) ∈ x.graph.edges → a ≠ b → a ∈ x.graph.vertices →
      b ∈ x.graph.vertices → a ∈ C ∨ b ∈ C := by
    intro a b hab hne ha hb
    have hmem : (a, b) ∈ vE x := by
      rw [vE, VertexCover.mem_uncoveredEdges_iff]; simp [hab, ha, hb, hne]
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
    have hua : uu x j = a := by rw [uu, List.getD_eq_getElem _ _ hj, hjeq]
    have hwb : ww x j = b := by rw [ww, List.getD_eq_getElem _ _ hj, hjeq]
    obtain ⟨hu, hw, -, -⟩ := vE_mem x hj
    have := hgad j hj
    rcases (show 0 < ext _ f ((vE x).length + j) ∨
        0 < ext _ f ((vE x).length + (vE x).length + j) by
      by_contra h; push Not at h; linarith) with h | h
    · left
      have hl : (vE x).length + j < (netOf x).edges.length := by rw [len_edges]; omega
      have hpos : 0 < f ⟨_, hl⟩ := by rw [hφ]; exact h
      have hin := inflow_pos hf (i := ⟨_, hl⟩) (v := idx x (uu x j) + 2)
        (by rw [← getD_eq_get, getD_b2 x hj]) hpos
      have := hvtxA _ (idx_uu_lt x hj) hin
      rw [← hua, hC, mem_filter, List.mem_toFinset]
      exact ⟨hu, this⟩
    · right
      have hl : (vE x).length + (vE x).length + j < (netOf x).edges.length := by
        rw [len_edges]; omega
      have hpos : 0 < f ⟨_, hl⟩ := by rw [hφ]; exact h
      have hin := inflow_pos hf (i := ⟨_, hl⟩) (v := idx x (ww x j) + 2)
        (by rw [← getD_eq_get, getD_b3 x hj]) hpos
      have := hvtxA _ (idx_ww_lt x hj) hin
      rw [← hwb, hC, mem_filter, List.mem_toFinset]
      exact ⟨hw, this⟩
  have hcover : ∀ u ∈ x.graph.vertices, ∀ w ∈ x.graph.vertices,
      x.graph.toSimpleGraph.Adj u w → u ∈ C ∨ w ∈ C := by
    intro u hu w hw hadj
    obtain ⟨hne, he⟩ := Cslib.Complexity.Graph.toSimpleGraph_adj.1 hadj
    rcases he with h | h
    · exact key u w h hne hu hw
    · exact (key w u h (Ne.symm hne) hw hu).symm
  have hcardC : C.card ≤ x.k := by
    have hsub : (range (vE x).length).image (fun j => (vV x).length + 2 + j) ∪
        C.image (fun u => idx x u + 2) ⊆ A := by
      intro v hv
      rcases mem_union.1 hv with h | h
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
        exact hedgeA j (mem_range.1 hj)
      · obtain ⟨u, hu, rfl⟩ := mem_image.1 h
        exact (mem_filter.1 hu).2
    have hdisj : Disjoint ((range (vE x).length).image (fun j => (vV x).length + 2 + j))
        (C.image (fun u => idx x u + 2)) := by
      rw [disjoint_left]
      intro v h1 h2
      obtain ⟨j, -, rfl⟩ := mem_image.1 h1
      obtain ⟨u, hu, hu'⟩ := mem_image.1 h2
      have := idx_lt x (List.mem_toFinset.1 (mem_filter.1 hu).1)
      omega
    have hc1 : ((range (vE x).length).image (fun j => (vV x).length + 2 + j)).card =
        (vE x).length := by
      rw [card_image_of_injective _ (fun a b h => by simpa using h), card_range]
    have hc2 : (C.image (fun u => idx x u + 2)).card = C.card := by
      refine card_image_of_injOn fun a ha b hb h => ?_
      have ha' := List.mem_toFinset.1 (mem_filter.1 ha).1
      exact (List.idxOf_inj ha').1 (by simpa [idx] using h)
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hc1, hc2] at this
    have hκ : A.card ≤ (vE x).length + x.k := hA
    omega
  rw [mem_VertexCover_iff_exists_card_le]
  refine ⟨nV_eq ▸ hk, C, fun v hv => mem_vV.1 (List.mem_toFinset.1 (mem_filter.1 hv).1),
    hcover, hcardC⟩

/-- The reduction from Vertex Cover. -/
theorem reduction :
    PolyTimeReducible encVertexCoverInstance Spec.enc VertexCover {i | IsYes i} :=
  ⟨netOf, netOf_pt, fun _ => ⟨yes_of_cover, cover_of_yes⟩⟩

end MNMF
