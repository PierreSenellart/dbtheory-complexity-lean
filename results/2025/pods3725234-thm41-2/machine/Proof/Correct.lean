import Proof.Bridge

namespace Proof

open Cslib.Complexity

variable (r : ℕ) (G : Graph)

theorem exists_slot {c : ℕ × ℕ} (hc : c ∈ ce G) :
    ∃ p ∈ (slotsOf r G).P, cg r G p.val = c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  have hlt : i * (r + 1) < MM r G := by
    rw [MM_eq, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hi (by omega)
  refine ⟨⟨i * (r + 1), by have := MM_le r G; omega⟩, ?_, ?_⟩
  · simp [slotsOf, hlt]
  · simp only [cg_eq, Nat.mul_div_cancel _ (Nat.succ_pos r), List.getD_eq_getElem _ _ hi]

theorem α_val {p : Fin (dimN r G)} (hp : p ∈ (slotsOf r G).P) :
    ((slotsOf r G).α p).val = MM r G + (cg r G p.val).1 := by
  simp only [slotsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact fn_val r G (cg_lt r G hp).1

theorem β_val {p : Fin (dimN r G)} (hp : p ∈ (slotsOf r G).P) :
    ((slotsOf r G).β p).val = MM r G + (cg r G p.val).2 := by
  simp only [slotsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact fn_val r G (cg_lt r G hp).2

theorem fn_vcoord_val {u : ℕ} (hu : u ∈ G.vertices) :
    (fn r G (MM r G + vcoord G u)).val = MM r G + vcoord G u := by
  have := vcoord_lt G hu
  exact fn_val r G (by rw [dimN_eq]; omega)

theorem α_eq_fn {p : Fin (dimN r G)} (_hp : p ∈ (slotsOf r G).P) :
    (slotsOf r G).α p = fn r G (MM r G + (cg r G p.val).1) := rfl

theorem β_eq_fn {p : Fin (dimN r G)} (_hp : p ∈ (slotsOf r G).P) :
    (slotsOf r G).β p = fn r G (MM r G + (cg r G p.val).2) := rfl

/-- Sets of coordinates meeting every edge correspond to vertex covers. -/
theorem hit_iff_cover (K : ℕ) :
    (∃ X : Finset (Fin (dimN r G)), X.card ≤ K + 1 ∧
      ∀ p ∈ (slotsOf r G).P, (slotsOf r G).α p ∈ X ∨ (slotsOf r G).β p ∈ X) ↔
    ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
        S.card ≤ K := by
  constructor
  · rintro ⟨X, hXc, hX⟩
    classical
    let g : ℕ → Fin (dimN r G) := fun u => fn r G (MM r G + vcoord G u)
    let S : Finset ℕ := (G.distinctVertices.filter fun u => decide (g u ∈ X)).toFinset
    have hS : ∀ u, u ∈ S ↔ u ∈ G.vertices ∧ g u ∈ X := by
      intro u
      simp [S, Cslib.Complexity.Graph.mem_distinctVertices]
    refine ⟨S, fun v hv => ((hS v).1 hv).1, ?_, ?_⟩
    · have key : ∀ e ∈ goodEdges G, e.1 ∈ S ∨ e.2 ∈ S := by
        intro e he
        have hc : (vcoord G e.1, vcoord G e.2) ∈ ce G :=
          List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩)
        obtain ⟨p, hp, hcg⟩ := exists_slot r G hc
        have he' := (mem_goodEdges G).1 he
        rcases hX p hp with h | h
        · rw [α_eq_fn r G hp, hcg] at h
          exact Or.inl ((hS _).2 ⟨he'.2.1, h⟩)
        · rw [β_eq_fn r G hp, hcg] at h
          exact Or.inr ((hS _).2 ⟨he'.2.2.1, h⟩)
      intro u hu v hv hadj
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj
      rcases hadj.2 with h | h
      · exact key (u, v) ((mem_goodEdges G).2 ⟨h, hu, hv, hadj.1⟩)
      · exact (key (v, u) ((mem_goodEdges G).2 ⟨h, hv, hu, fun h' => hadj.1 h'.symm⟩)).symm
    · -- the extra edge uses one coordinate of `X` outside the image of `S`
      have h0 : (⟨0, by have := le_MM r G; have := MM_le r G; omega⟩ : Fin (dimN r G)) ∈
          (slotsOf r G).P := by
        simp only [slotsOf, Finset.mem_filter, Finset.mem_univ, true_and]
        have := le_MM r G; omega
      have hcg0 : cg r G 0 = (0, 1) := by rw [cg_eq]; simp [ce]
      obtain ⟨w, hwX, hwv⟩ : ∃ w ∈ X, w.val < MM r G + 2 := by
        rcases hX _ h0 with h | h
        · exact ⟨_, h, by rw [α_val r G h0, hcg0]; omega⟩
        · exact ⟨_, h, by rw [β_val r G h0, hcg0]; omega⟩
      have hsub : S.image g ⊆ X.erase w := by
        intro y hy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨hu1, hu2⟩ := (hS u).1 hu
        refine Finset.mem_erase.2 ⟨fun h => ?_, hu2⟩
        have := congrArg Fin.val h
        rw [fn_vcoord_val r G hu1] at this
        simp only [vcoord] at this
        omega
      have hinj : Set.InjOn g S := by
        intro u hu v hv h
        have hu1 := ((hS u).1 hu).1
        have hv1 := ((hS v).1 hv).1
        have := congrArg Fin.val h
        simp only [g] at this
        rw [fn_vcoord_val r G hu1, fn_vcoord_val r G hv1] at this
        simp only [vcoord] at this
        exact (List.idxOf_inj (Cslib.Complexity.Graph.mem_distinctVertices.2 hu1)).1 (by omega)
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hwX] at this
      omega
  · rintro ⟨S, hSV, hcover, hSc⟩
    classical
    let X : Finset (Fin (dimN r G)) :=
      insert (fn r G (MM r G)) (S.image fun u => fn r G (MM r G + vcoord G u))
    refine ⟨X, ?_, ?_⟩
    · calc X.card ≤ (S.image fun u => fn r G (MM r G + vcoord G u)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ S.card + 1 := by have := Finset.card_image_le (s := S)
                                (f := fun u => fn r G (MM r G + vcoord G u)); omega
        _ ≤ K + 1 := by omega
    · intro p hp
      have hp' : p.val < MM r G := by
        simpa [slotsOf] using hp
      rcases mem_ce_cases G (cg_mem_ce r G hp') with hc | ⟨e, he, hc⟩
      · left
        rw [α_eq_fn r G hp, hc]
        simp [X]
      · have he' := (mem_goodEdges G).1 he
        have hadj : G.toSimpleGraph.Adj e.1 e.2 :=
          Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨he'.2.2.2, Or.inl he'.1⟩
        rcases hcover e.1 he'.2.1 e.2 he'.2.2.1 hadj with h | h
        · left
          rw [α_eq_fn r G hp, hc]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)
        · right
          rw [β_eq_fn r G hp, hc]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)

theorem isYes_iff (x : VertexCoverInstance) (hq : Odd (2 * r + 1)) :
    Problem.IsYes ⟨2 * r + 1, hq⟩ (inst r x) ↔ x ∈ VertexCover := by
  show (0 < dimN r x.graph ∧
      2 * r + 1 ≤ (((posList r x.graph).map (toVec (dimN r x.graph))).toFinset ∪
        ((negList r x.graph).map (toVec (dimN r x.graph))).toFinset).card ∧ 0 < target x ∧
      ∃ X : Finset (Fin (dimN r x.graph)), X.card ≤ target x ∧
        Problem.IsSufficientReason (2 * r + 1)
          ((posList r x.graph).map (toVec (dimN r x.graph))).toFinset
          ((negList r x.graph).map (toVec (dimN r x.graph))).toFinset (fun _ => false) X) ↔ _
  rw [poss_eq, negs_eq]
  simp only [Slots.isSufficientReason_iff, dimN_pos, (slotsOf r x.graph).card_union, true_and]
  rw [mem_VertexCover_iff_exists_card_le, ← Cslib.Complexity.Graph.length_distinctVertices]
  unfold target
  split_ifs with hK
  · simp only [Nat.zero_lt_succ, true_and, hK]
    exact hit_iff_cover r x.graph x.k
  · simp [hK]

end Proof
