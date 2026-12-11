import Proof.Core3

/-!
# NP-hardness: correctness of the reduction from Vertex Cover
-/

namespace Proof

open Finset Problem Cslib.Complexity Turing.MultiTapeTM

theorem build_eq (p : ℕ) (x : VertexCoverInstance) :
    build p x = ⟨SpOf p x.graph.distinctVertices (x.graph.edges.filter (goodEdge x.graph)),
      SmOf p x.graph.distinctVertices.length,
      List.replicate (dim p x.graph.distinctVertices.length) true, x.k + 1, 1⟩ := rfl

theorem goodEdge_iff (G : Graph) (e : ℕ × ℕ) :
    goodEdge G e = true ↔ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp [goodEdge, and_assoc]

theorem red_mem_iff (p : ℕ) (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ IsYes ⟨2 * p + 1, ⟨p, rfl⟩⟩ (red p x) := by
  obtain ⟨G, k⟩ := x
  rw [mem_VertexCover_iff_exists_card_le_mk, ← Cslib.Complexity.Graph.length_distinctVertices]
  unfold red
  simp only
  split_ifs with hk
  · rw [build_eq]
    set vs := G.distinctVertices with hvs
    set es := G.edges.filter (goodEdge G) with hes
    have hnd : vs.Nodup := G.nodup_distinctVertices
    have hmemvs : ∀ v, v ∈ vs ↔ v ∈ G.vertices := fun v => Graph.mem_distinctVertices
    have hesvs : ∀ e ∈ es, e.1 ∈ vs := by
      intro e he
      rw [hes, List.mem_filter, goodEdge_iff] at he
      exact (hmemvs _).2 he.2.1
    simp only [IsYes]
    have hwf : WellFormed (2 * p + 1) ⟨SpOf p vs es, SmOf p vs.length,
        List.replicate (dim p vs.length) true, k + 1, 1⟩ := by
      refine ⟨?_, ?_, card_union_ge p vs es, Nat.one_pos, Nat.succ_pos _⟩
      · simp only [List.length_replicate, dim_eq]; omega
      · intro v hv
        simp only [List.length_replicate]
        rcases mem_union.1 hv with hv | hv
        · rcases mem_SpOf.1 hv with ⟨e, -, rfl⟩ | rfl | hv
          · exact length_ind _ _
          · exact length_ind _ _
          · obtain ⟨t, -, rfl⟩ := mem_image.1 hv; exact length_ind _ _
        · obtain ⟨j, -, rfl⟩ := mem_SmOf.1 hv; exact length_ind _ _
    have hfx := fx_pos p vs es
    constructor
    · rintro ⟨-, S, hSV, hScov, hScard⟩
      refine ⟨hwf, yOf p vs S, by rw [List.length_replicate]; exact length_ind _ _, ?_, ?_⟩
      · intro h
        have hcov : ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S := by
          intro e he
          rw [hes, List.mem_filter, goodEdge_iff] at he
          obtain ⟨he, h1, h2, h3⟩ := he
          exact hScov _ h1 _ h2 (Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨h3, Or.inl he⟩)
        exact fy_of_cover p vs hnd es S hcov (fun v hv => (hmemvs v).2 (hSV v hv)) (h.1 hfx)
      · simp only [Nat.mul_one]
        have hl : (yOf p vs S).length = dim p vs.length := length_ind _ _
        rw [hamming_replicate _ (yOf p vs S) hl]
        have := zc_yOf p vs hnd S
        omega
    · rintro ⟨-, y, hyl, hcls, hd⟩
      simp only [List.length_replicate] at hyl
      simp only [Nat.mul_one] at hd
      rw [hamming_replicate _ _ hyl] at hd
      have hfy : ¬ classifiesPositive (2 * p + 1) (SpOf p vs es) (SmOf p vs.length) y :=
        fun h => hcls ⟨fun _ => h, fun _ => hfx⟩
      obtain ⟨S, hSV, hScov, hScard⟩ :=
        cover_of_fy p vs es hesvs y hyl (by omega) hfy
      refine ⟨hk, S, fun v hv => (hmemvs v).1 (hSV v hv), ?_, by omega⟩
      intro u hu v hv huv
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
      obtain ⟨hne, h | h⟩ := huv
      · exact hScov (u, v) (by rw [hes, List.mem_filter, goodEdge_iff]; exact ⟨h, hu, hv, hne⟩)
      · exact (hScov (v, u) (by
          rw [hes, List.mem_filter, goodEdge_iff]; exact ⟨h, hv, hu, Ne.symm hne⟩)).symm
  · simp only [IsYes, WellFormed, noInst, List.length_nil, lt_self_iff_false, false_and,
      iff_false]
    rintro ⟨h, -⟩
    exact hk h

theorem npHard (p : ℕ) :
    NPHard Spec.enc {i | IsYes ⟨2 * p + 1, ⟨p, rfl⟩⟩ i} :=
  VertexCover_npHard.trans ⟨red p, red_polyTime p, fun x => red_mem_iff p x⟩

end Proof
