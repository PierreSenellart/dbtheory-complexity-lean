import Proof.Walks

/-!
# Correctness of the reduction

Proposition 4.2 of the full version, specialized to the 9-subdivision obtained from the gadget of
Figure 4a: the input graph has a vertex cover of size `k` iff the encoding has a contingency set
of size `k + 4 m`, where `m` is the number of gadget copies.
-/

namespace Proof

open Problem Cslib.Complexity

variable {G : Graph}

theorem good_of_mem_zipIdx {e : (ℕ × ℕ) × ℕ} (he : e ∈ (goodEdges G).zipIdx) :
    e.1 ∈ G.edges ∧ e.1.1 ≠ e.1.2 ∧ e.1.1 ∈ G.vertices ∧ e.1.2 ∈ G.vertices := by
  have h : e.1 ∈ goodEdges G := by
    rw [List.mem_zipIdx_iff_getElem?] at he
    exact List.mem_of_getElem? he
  simp only [goodEdges, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩

theorem mem_zipIdx_getD {j : ℕ} (hj : j < (goodEdges G).length) :
    ((goodEdges G).getD j (0, 0), j) ∈ (goodEdges G).zipIdx := by
  rw [List.mem_zipIdx_iff_getElem?]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem length_flatMap_four {α : Type*} (l : List α) (f : α → List Fact)
    (hf : ∀ a, (f a).length = 4) : (l.flatMap f).length = 4 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, hf, ih]; ring

/-! ### From vertex covers to contingency sets -/

/-- The facts of a gadget copy removed for a vertex cover `S`. -/
def choice (S : Finset ℕ) (e : (ℕ × ℕ) × ℕ) : List Fact :=
  if e.1.1 ∈ S then [P e.1.1 e.1.2 e.2 2, P e.1.1 e.1.2 e.2 4, P e.1.1 e.1.2 e.2 6,
    P e.1.1 e.1.2 e.2 8]
  else [P e.1.1 e.1.2 e.2 1, P e.1.1 e.1.2 e.2 3, P e.1.1 e.1.2 e.2 5, P e.1.1 e.1.2 e.2 7]

theorem forward {k : ℕ} {S : Finset ℕ}
    (hS : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S)
    (hcard : S.card ≤ k) :
    IsYes ⟨(gadgetFacts G).toFinset, k + 4 * (goodEdges G).length⟩ := by
  classical
  set D := (gadgetFacts G).toFinset
  set X := S.image F ∪ ((goodEdges G).zipIdx.flatMap (choice S)).toFinset
  refine ⟨X ∩ D, ⟨Finset.inter_subset_right, ?_⟩, ?_⟩
  · rintro ⟨w, hw, hl⟩
    have hwD : IsWalk D w := ⟨fun f hf => (Finset.mem_sdiff.1 (hw.1 f hf)).1, hw.2⟩
    obtain ⟨e, he, i, hi, h1, h2⟩ := walk_hits hwD hl
    have hout : ∀ f ∈ w, f ∉ X := fun f hf hX =>
      (Finset.mem_sdiff.1 (hw.1 f hf)).2 (Finset.mem_inter.2 ⟨hX, (Finset.mem_sdiff.1 (hw.1 f hf)).1⟩)
    have hFX : ∀ v ∈ S, F v ∈ X := fun v hv => Finset.mem_union_left _ (Finset.mem_image_of_mem F hv)
    have hCX : ∀ f ∈ choice S e, f ∈ X := fun f hf =>
      Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨e, he, hf⟩))
    obtain ⟨hedge, hne, hu, hv⟩ := good_of_mem_zipIdx he
    suffices P e.1.1 e.1.2 e.2 i ∈ X ∨ P e.1.1 e.1.2 e.2 (i + 1) ∈ X by
      rcases this with h | h
      · exact hout _ h1 h
      · exact hout _ h2 h
    by_cases huS : e.1.1 ∈ S
    · interval_cases i <;>
        first
        | (left; exact hFX _ huS)
        | (left; apply hCX; (simp [choice, huS]; done))
        | (right; apply hCX; (simp [choice, huS]; done))
    · have hvS : e.1.2 ∈ S := by
        rcases hS _ hu _ hv (Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨hne, Or.inl hedge⟩) with h | h
        · exact absurd h huS
        · exact h
      interval_cases i <;>
        first
        | (right; exact hFX _ hvS)
        | (left; apply hCX; (simp [choice, huS]; done))
        | (right; apply hCX; (simp [choice, huS]; done))
  · calc (X ∩ D).card ≤ X.card := Finset.card_le_card Finset.inter_subset_left
      _ ≤ (S.image F).card + ((goodEdges G).zipIdx.flatMap (choice S)).toFinset.card :=
          Finset.card_union_le _ _
      _ ≤ S.card + ((goodEdges G).zipIdx.flatMap (choice S)).length :=
          Nat.add_le_add Finset.card_image_le (List.toFinset_card_le _)
      _ = S.card + 4 * (goodEdges G).length := by
          rw [length_flatMap_four _ _ (fun e => by unfold choice; split_ifs <;> rfl),
            List.length_zipIdx]
      _ ≤ k + 4 * (goodEdges G).length := by omega

/-! ### From contingency sets to vertex covers -/

/-- A set meeting pairwise disjoint lists has at least as many elements as there are lists. -/
theorem length_le_card_of_hits (Ms : List (List Fact)) :
    ∀ (s : Finset Fact), Ms.Pairwise (fun A B => ∀ a ∈ A, a ∉ B) →
      (∀ A ∈ Ms, ∃ f ∈ A, f ∈ s) → Ms.length ≤ s.card := by
  induction Ms with
  | nil => intros; simp
  | cons A Ms ih =>
    intro s hdisj hhit
    obtain ⟨f, hfA, hfs⟩ := hhit A List.mem_cons_self
    have := ih (s.erase f) (List.Pairwise.of_cons hdisj) (fun B hB => by
      obtain ⟨g, hgB, hgs⟩ := hhit B (List.mem_cons_of_mem _ hB)
      refine ⟨g, hgB, Finset.mem_erase.2 ⟨?_, hgs⟩⟩
      rintro rfl
      exact List.rel_of_pairwise_cons hdisj hB g hfA hgB)
    rw [Finset.card_erase_of_mem hfs] at this
    have : 0 < s.card := Finset.card_pos.2 ⟨f, hfs⟩
    simp only [List.length_cons]
    omega

/-- Facts whose head is a vertex node `t_w`. -/
def IsEnd (f : Fact) : Prop := f.head % 32 = 1

instance : DecidablePred IsEnd := fun f => inferInstanceAs (Decidable (f.head % 32 = 1))

/-- The internal facts of copy `j` in `D'`. -/
def inner (D' : Finset Fact) (j : ℕ) : Finset Fact :=
  (D'.filter fun f => ¬ IsEnd f).filter fun f => f.head / 32 = j

theorem mem_inner_of {D' : Finset Fact} {j : ℕ} {f : Fact} (hfD : f ∈ D')
    (h1 : f.head % 32 ≠ 1) (h2 : f.head / 32 = j) : f ∈ inner D' j := by
  rw [inner, Finset.mem_filter, Finset.mem_filter]
  exact ⟨⟨hfD, h1⟩, h2⟩

theorem mem_inner_of_mem_M {D' : Finset Fact} {u v j i : ℕ} (hi1 : 1 ≤ i) (hi7 : i ≤ 7)
    {f : Fact} (hf : f ∈ M u v j i) (hfD : f ∈ D') : f ∈ inner D' j := by
  rw [inner, Finset.mem_filter, Finset.mem_filter]
  refine ⟨⟨hfD, ?_⟩, ?_⟩ <;>
  · interval_cases i <;> simp only [M, List.mem_cons, List.mem_nil_iff, or_false] at hf <;>
      rcases hf with rfl | rfl | rfl <;> simp [IsEnd, Fact.head, nd] <;> omega

macro "pairwise_tac" : tactic => `(tactic| (
  simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, M, false_implies, implies_true]
  simp only [Prod.mk.injEq, nd, reduceCtorEq, and_false, false_and, or_false, false_or,
    not_false_eq_true, and_true, true_and]
  omega))

theorem inner_four {D' : Finset Fact} {u v j : ℕ}
    (hit : ∀ i < 9, ∃ f ∈ M u v j i, f ∈ D') : 4 ≤ (inner D' j).card := by
  have := length_le_card_of_hits [M u v j 1, M u v j 3, M u v j 5, M u v j 7] (inner D' j)
    (by pairwise_tac) (by
      intro A hA
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl
      · obtain ⟨f, hf, hfD⟩ := hit 1 (by norm_num)
        exact ⟨f, hf, mem_inner_of_mem_M (by norm_num) (by norm_num) hf hfD⟩
      · obtain ⟨f, hf, hfD⟩ := hit 3 (by norm_num)
        exact ⟨f, hf, mem_inner_of_mem_M (by norm_num) (by norm_num) hf hfD⟩
      · obtain ⟨f, hf, hfD⟩ := hit 5 (by norm_num)
        exact ⟨f, hf, mem_inner_of_mem_M (by norm_num) (by norm_num) hf hfD⟩
      · obtain ⟨f, hf, hfD⟩ := hit 7 (by norm_num)
        exact ⟨f, hf, mem_inner_of_mem_M (by norm_num) (by norm_num) hf hfD⟩)
  simpa using this

theorem inner_five {D' : Finset Fact} {u v j : ℕ}
    (hit : ∀ i < 9, ∃ f ∈ M u v j i, f ∈ D') (hu : F u ∉ D') (hv : F v ∉ D') :
    5 ≤ (inner D' j).card := by
  have := length_le_card_of_hits
    [[(32 * u + 1, .x, nd j 1), (nd j 1, .b, nd j 2)], M u v j 2, M u v j 4, M u v j 6,
      [(32 * v + 1, .x, nd j 15), (nd j 15, .b, nd j 16)]] (inner D' j)
    (by pairwise_tac) (by
      intro A hA
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨f, hf, hfD⟩ := hit 0 (by norm_num)
        simp only [M, List.mem_cons, List.mem_nil_iff, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact absurd hfD hu
        · exact ⟨_, List.mem_cons_self, mem_inner_of hfD (by simp only [Fact.head, nd]; omega)
            (by simp only [Fact.head, nd]; omega)⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, mem_inner_of hfD
            (by simp only [Fact.head, nd]; omega) (by simp only [Fact.head, nd]; omega)⟩
      · obtain ⟨f, hf, hfD⟩ := hit 2 (by norm_num)
        exact ⟨f, hf, mem_inner_of_mem_M (by norm_num) (by norm_num) hf hfD⟩
      · obtain ⟨f, hf, hfD⟩ := hit 4 (by norm_num)
        exact ⟨f, hf, mem_inner_of_mem_M (by norm_num) (by norm_num) hf hfD⟩
      · obtain ⟨f, hf, hfD⟩ := hit 6 (by norm_num)
        exact ⟨f, hf, mem_inner_of_mem_M (by norm_num) (by norm_num) hf hfD⟩
      · obtain ⟨f, hf, hfD⟩ := hit 8 (by norm_num)
        simp only [M, List.mem_cons, List.mem_nil_iff, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact absurd hfD hv
        · exact ⟨_, List.mem_cons_self, mem_inner_of hfD (by simp only [Fact.head, nd]; omega)
            (by simp only [Fact.head, nd]; omega)⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, mem_inner_of hfD
            (by simp only [Fact.head, nd]; omega) (by simp only [Fact.head, nd]; omega)⟩)
  simpa using this

theorem F_of_end {f : Fact} (hf : f ∈ gadgetFacts G) (h : f.head % 32 = 1) :
    ∃ e ∈ (goodEdges G).zipIdx, f = F e.1.1 ∨ f = F e.1.2 := by
  obtain ⟨⟨⟨u, v⟩, j⟩, he, hf⟩ := mem_gadgetFacts.1 hf
  refine ⟨_, he, ?_⟩
  simp only [gadget, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh <;> subst hh <;>
    simp [Fact.head, nd] at h ⊢ <;> omega

theorem backward {k : ℕ}
    (hyes : IsYes ⟨(gadgetFacts G).toFinset, k + 4 * (goodEdges G).length⟩) :
    ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
        S.card ≤ k := by
  classical
  obtain ⟨D', ⟨hsub, hnot⟩, hcard⟩ := hyes
  simp only at hsub hcard
  set E := goodEdges G
  set m := E.length
  have hit : ∀ e ∈ E.zipIdx, ∀ i < 9, ∃ f ∈ M e.1.1 e.1.2 e.2 i, f ∈ D' := by
    intro e he i hi
    by_contra h
    push Not at h
    obtain ⟨⟨hwD, hch⟩, hl⟩ := M_walk he hi
    exact hnot ⟨_, ⟨fun f hf => Finset.mem_sdiff.2 ⟨hwD f hf, h f hf⟩, hch⟩, hl⟩
  let ej : ℕ → ℕ × ℕ := fun j => E.getD j (0, 0)
  let Bad := (Finset.range m).filter fun j => F (ej j).1 ∉ D' ∧ F (ej j).2 ∉ D'
  let S0 := (D'.filter IsEnd).image fun f => f.1 / 32
  refine ⟨S0 ∪ Bad.image fun j => (ej j).1, ?_, ?_, ?_⟩
  · -- declared vertices
    intro w hw
    rcases Finset.mem_union.1 hw with hw | hw
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hw
      rw [Finset.mem_filter] at hf
      obtain ⟨e, he, hfe | hfe⟩ := F_of_end (List.mem_toFinset.1 (hsub hf.1)) hf.2 <;>
        subst hfe <;> obtain ⟨-, -, hu, hv⟩ := good_of_mem_zipIdx he
      · simpa using hu
      · simpa using hv
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
      have hjm : j < m := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      exact (good_of_mem_zipIdx (mem_zipIdx_getD hjm)).2.2.1
  · -- cover
    intro u hu v hv huv
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
    obtain ⟨hne, hedge⟩ := huv
    obtain ⟨e0, he0, he0uv⟩ : ∃ e0 ∈ G.edges, e0 = (u, v) ∨ e0 = (v, u) := by
      rcases hedge with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    have hgood : e0 ∈ E := by
      simp only [E, goodEdges, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      rcases he0uv with rfl | rfl
      · exact ⟨he0, ⟨hne, hu⟩, hv⟩
      · exact ⟨he0, ⟨Ne.symm hne, hv⟩, hu⟩
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hgood
    have hej : ej j = e0 := by
      simp [ej, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hje]
    have hcov : e0.1 ∈ S0 ∪ Bad.image (fun j => (ej j).1) ∨
        e0.2 ∈ S0 ∪ Bad.image (fun j => (ej j).1) := by
      by_cases h1 : F e0.1 ∈ D'
      · left
        refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨F e0.1, ?_, by simp⟩)
        rw [Finset.mem_filter]
        exact ⟨h1, by simp only [IsEnd, Fact.head]; omega⟩
      by_cases h2 : F e0.2 ∈ D'
      · right
        refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨F e0.2, ?_, by simp⟩)
        rw [Finset.mem_filter]
        exact ⟨h2, by simp only [IsEnd, Fact.head]; omega⟩
      left
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, ?_, by rw [hej]⟩)
      rw [Finset.mem_filter, hej]
      exact ⟨Finset.mem_range.2 hj, h1, h2⟩
    rcases he0uv with rfl | rfl
    · exact hcov
    · exact hcov.symm
  · -- cardinality
    have hinner : ∀ j ∈ Finset.range m, 4 + (if F (ej j).1 ∉ D' ∧ F (ej j).2 ∉ D' then 1 else 0)
        ≤ (inner D' j).card := by
      intro j hj
      have he := mem_zipIdx_getD (Finset.mem_range.1 hj)
      have h4 := inner_four (hit _ he)
      split_ifs with hb
      · exact inner_five (hit _ he) hb.1 hb.2
      · simpa using h4
    have hsum := Finset.sum_le_sum hinner
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      Finset.sum_boole] at hsum
    have hfib : ∑ j ∈ Finset.range m, (inner D' j).card ≤ (D'.filter fun f => ¬ IsEnd f).card := by
      simp only [inner]
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      exact Finset.card_filter_le _ _
    have hsplit := Finset.card_filter_add_card_filter_not (s := D') IsEnd
    have hS0 : S0.card ≤ (D'.filter IsEnd).card := Finset.card_image_le
    have hU := Finset.card_union_le S0 (Bad.image fun j => (ej j).1)
    have hBad : (Bad.image fun j => (ej j).1).card ≤ Bad.card := Finset.card_image_le
    have hBadEq : Bad.card =
        ((Finset.range m).filter fun j => F (ej j).1 ∉ D' ∧ F (ej j).2 ∉ D').card := rfl
    simp only [Nat.cast_id] at hsum
    omega

end Proof
