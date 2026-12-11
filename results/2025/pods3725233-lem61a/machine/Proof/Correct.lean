import Proof.Reduce

/-!
# Correctness of the reduction (Proposition 6.2 of the paper)
-/

namespace Proof

open Turing.MultiTapeTM Cslib.Complexity

/-- The left-hand side of the constraint of `Δ(DC)` for the set `V`, computed on the list of
constraints paired with their entries. -/
noncomputable def wsum (V : Finset ℕ) (L : List (Problem.DegreeConstraint × (ℕ × ℕ))) : ℝ :=
  ((L.filter (fun q => decide (Sel V q.1))).map (fun q => (q.2.1 : ℝ) / q.2.2)).sum

theorem wsum_append (V : Finset ℕ) (L₁ L₂ : List (Problem.DegreeConstraint × (ℕ × ℕ))) :
    wsum V (L₁ ++ L₂) = wsum V L₁ + wsum V L₂ := by
  simp [wsum, List.filter_append]

theorem wsum_map_const {β : Type} (V : Finset ℕ) (D : β → Problem.DegreeConstraint) (p q : ℕ) :
    ∀ L : List β, wsum V (L.map (fun z => (D z, (p, q)))) =
      ((L.filter (fun z => decide (Sel V (D z)))).length : ℝ) * ((p : ℝ) / q)
  | [] => by simp [wsum]
  | z :: L => by
    have ih := wsum_map_const V D p q L
    simp only [wsum, List.map_cons, List.filter_cons] at ih ⊢
    split_ifs with h
    · simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      push_cast; ring
    · exact ih

theorem isYes_iff_exists (I : Problem.Instance) :
    Problem.IsYes I ↔ Problem.WellFormed I ∧
      ∃ V : Finset ℕ, V ⊂ Finset.range I.n ∧ wsum V (I.dc.zip I.delta) < 1 := by
  constructor
  · rintro ⟨hI, hD⟩
    simp only [Problem.Delta, Set.mem_ofPred_eq, not_and, not_forall] at hD
    obtain ⟨V, hV, hlt⟩ := hD (deltaHat_nonneg I)
    refine ⟨hI, V, hV, ?_⟩
    have := sum_filter_eq_list (Sel V) (fun q => (q.1 : ℝ) / (q.2 : ℝ)) I.dc I.delta hI.2.1
    rw [not_le] at hlt
    unfold wsum
    rw [← this]
    exact hlt
  · rintro ⟨hI, V, hV, hlt⟩
    refine ⟨hI, fun hD => ?_⟩
    have h1 := hD.2 V hV
    have := sum_filter_eq_list (Sel V) (fun q => (q.1 : ℝ) / (q.2 : ℝ)) I.dc I.delta hI.2.1
    unfold wsum at hlt
    rw [← this] at hlt
    exact absurd h1 (not_le.2 hlt)


theorem zip_T (x : VertexCoverInstance) : ((T x).map Prod.fst).zip ((T x).map Prod.snd) = T x := by
  rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]

theorem sel_singleton (V : Finset ℕ) (j : ℕ) : Sel V ⟨∅, {j}⟩ ↔ j ∉ V := by
  simp [Sel]

theorem sel_range (V : Finset ℕ) (S : Finset ℕ) (n : ℕ) (hV : V ⊂ Finset.range n) :
    Sel V ⟨S, Finset.range n⟩ ↔ S ⊆ V := by
  have := (Finset.ssubset_def.1 hV).2
  simp [Sel, this]

theorem real_lt (a b c k : ℕ) :
    (a : ℝ) * ((1 : ℕ) / ((k + 1 : ℕ) : ℝ)) + (b : ℝ) * ((1 : ℕ) / ((1 : ℕ) : ℝ)) +
      (c : ℝ) * ((1 : ℕ) / ((1 : ℕ) : ℝ)) < 1 ↔ a ≤ k ∧ b = 0 ∧ c = 0 := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  push_cast
  simp only [div_one, mul_one]
  constructor
  · intro h
    have ha : 0 ≤ (a : ℝ) * (1 / ((k : ℝ) + 1)) := by positivity
    have hb : b = 0 := by
      by_contra hb
      have : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hb
      have : (0 : ℝ) ≤ c := by positivity
      linarith
    have hc : c = 0 := by
      by_contra hc
      have : (1 : ℝ) ≤ c := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc
      have : (0 : ℝ) ≤ b := by positivity
      linarith
    subst hb hc
    refine ⟨?_, rfl, rfl⟩
    simp only [Nat.cast_zero, add_zero] at h
    rw [mul_one_div, div_lt_one hk] at h
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h)
  · rintro ⟨ha, rfl, rfl⟩
    simp only [Nat.cast_zero, add_zero]
    rw [mul_one_div, div_lt_one hk]
    have : (a : ℝ) ≤ k := by exact_mod_cast ha
    linarith

theorem length_filter_range_not_mem (m : ℕ) (V : Finset ℕ) :
    ((List.range m).filter (fun j => decide (j ∉ V))).length = (Finset.range m \ V).card := by
  rw [Finset.sdiff_eq_filter]
  rfl

theorem step1 (m k : ℕ) (Se : ℕ × ℕ → Finset ℕ) (hSe : ∀ e, Se e ⊆ Finset.range m)
    (E : List (ℕ × ℕ)) :
    (∃ V : Finset ℕ, V ⊂ Finset.range (m + 1) ∧ (Finset.range m \ V).card ≤ k ∧
        (∀ e ∈ E, ¬ Se e ⊆ V) ∧ m ∉ V) ↔
      (∃ T ⊆ Finset.range m, T.card ≤ k ∧ ∀ e ∈ E, ∃ j ∈ T, j ∈ Se e) := by
  constructor
  · rintro ⟨V, -, hcard, hE, -⟩
    refine ⟨Finset.range m \ V, Finset.sdiff_subset, hcard, fun e he => ?_⟩
    obtain ⟨j, hj, hjV⟩ := Finset.not_subset.1 (hE e he)
    exact ⟨j, Finset.mem_sdiff.2 ⟨hSe e hj, hjV⟩, hj⟩
  · rintro ⟨T, hT, hcard, hE⟩
    refine ⟨Finset.range m \ T, ?_, ?_, fun e he => ?_, ?_⟩
    · rw [Finset.ssubset_iff_of_subset
        (Finset.sdiff_subset.trans (Finset.range_subset_range.2 (Nat.le_succ m)))]
      exact ⟨m, Finset.mem_range.2 (Nat.lt_succ_self m), by simp⟩
    · rwa [Finset.sdiff_sdiff_eq_self hT]
    · obtain ⟨j, hjT, hj⟩ := hE e he
      intro hsub
      exact (Finset.mem_sdiff.1 (hsub hj)).2 hjT
    · simp

theorem mem_edgesOK {G : Graph} {e : ℕ × ℕ} :
    e ∈ edgesOK G ↔ e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp [edgesOK, and_assoc]

theorem step2 (G : Graph) (k : ℕ) :
    (∃ T ⊆ Finset.range (nV G), T.card ≤ k ∧
        ∀ e ∈ edgesOK G, ∃ j ∈ T, j ∈ (edgeSet G e).toFinset) ↔
      ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
        (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
          S.card ≤ k := by
  set l := G.distinctVertices with hl
  have hnd : l.Nodup := G.nodup_distinctVertices
  have hm : nV G = l.length := rfl
  have hmem : ∀ j < nV G, l.getD j 0 ∈ G.vertices := fun j hj => by
    rw [List.getD_eq_getElem _ _ hj]
    exact Cslib.Complexity.Graph.mem_distinctVertices.1 (List.getElem_mem _)
  constructor
  · rintro ⟨T, hT, hcard, hE⟩
    refine ⟨T.image (fun j => l.getD j 0), fun v hv => ?_, fun u hu v hv huv => ?_,
      Finset.card_image_le.trans hcard⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
      exact hmem j (Finset.mem_range.1 (hT hj))
    · rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
      obtain ⟨hne, he | he⟩ := huv
      · obtain ⟨j, hjT, hj⟩ := hE (u, v) (mem_edgesOK.2 ⟨he, hu, hv, hne⟩)
        obtain ⟨-, h | h⟩ := mem_edgeSet.1 (List.mem_toFinset.1 hj)
        · exact Or.inl (Finset.mem_image.2 ⟨j, hjT, h⟩)
        · exact Or.inr (Finset.mem_image.2 ⟨j, hjT, h⟩)
      · obtain ⟨j, hjT, hj⟩ := hE (v, u) (mem_edgesOK.2 ⟨he, hv, hu, hne.symm⟩)
        obtain ⟨-, h | h⟩ := mem_edgeSet.1 (List.mem_toFinset.1 hj)
        · exact Or.inr (Finset.mem_image.2 ⟨j, hjT, h⟩)
        · exact Or.inl (Finset.mem_image.2 ⟨j, hjT, h⟩)
  · rintro ⟨S, hSV, hS, hcard⟩
    refine ⟨(Finset.range (nV G)).filter (fun j => l.getD j 0 ∈ S), Finset.filter_subset _ _,
      ?_, fun e he => ?_⟩
    · refine le_trans (Finset.card_le_card_of_injOn (fun j => l.getD j 0) ?_ ?_) hcard
      · intro j hj
        exact (Finset.mem_filter.1 hj).2
      · intro i hi j hj hij
        have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
        have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
        dsimp only at hij
        rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hij
        exact (hnd.getElem_inj_iff).1 hij
    · obtain ⟨he, h1, h2, hne⟩ := mem_edgesOK.1 he
      have hadj : G.toSimpleGraph.Adj e.1 e.2 := Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨hne, Or.inl he⟩
      have hpos : ∀ w ∈ G.vertices, ∃ j < nV G, l.getD j 0 = w := by
        intro w hw
        have hw' : w ∈ l := Cslib.Complexity.Graph.mem_distinctVertices.2 hw
        refine ⟨l.idxOf w, List.idxOf_lt_length_iff.2 hw', ?_⟩
        rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hw')]
        exact List.getElem_idxOf _
      rcases hS _ h1 _ h2 hadj with h | h
      · obtain ⟨j, hj, hjw⟩ := hpos _ h1
        exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hjw ▸ h⟩,
          List.mem_toFinset.2 (mem_edgeSet.2 ⟨hj, Or.inl hjw⟩)⟩
      · obtain ⟨j, hj, hjw⟩ := hpos _ h2
        exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hjw ▸ h⟩,
          List.mem_toFinset.2 (mem_edgeSet.2 ⟨hj, Or.inr hjw⟩)⟩


theorem wellFormed_red (x : VertexCoverInstance) :
    Problem.WellFormed ⟨nV x.graph + 1, (T x).map Prod.fst, (T x).map Prod.snd⟩ := by
  refine ⟨fun c hc => ?_, by simp, fun p hp => ?_⟩
  · simp only [T, List.map_append, List.map_map, List.mem_append, List.mem_map,
      Function.comp_apply, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (⟨j, hj, rfl⟩ | ⟨e, he, rfl⟩) | ⟨_, rfl, rfl⟩
    · refine ⟨Finset.empty_subset _, ?_⟩
      simp only [Finset.singleton_subset_iff, Finset.mem_range]
      omega
    · refine ⟨fun j hj => ?_, subset_rfl⟩
      have := (mem_edgeSet.1 (List.mem_toFinset.1 hj)).1
      exact Finset.mem_range.2 (by omega)
    · refine ⟨by simp, subset_rfl⟩
  · simp only [T, List.map_append, List.map_map, List.mem_append, List.mem_map,
      Function.comp_apply, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (⟨j, -, rfl⟩ | ⟨e, -, rfl⟩) | ⟨_, rfl, rfl⟩ <;> simp

theorem cA_eq (m : ℕ) (V : Finset ℕ) :
    ((List.range m).filter (fun j => decide (Sel V ⟨∅, {j}⟩))).length =
      (Finset.range m \ V).card := by
  rw [← length_filter_range_not_mem]
  congr 2
  funext j
  simp [sel_singleton]

theorem wsum_T (x : VertexCoverInstance) (V : Finset ℕ) :
    wsum V (T x) =
      (((List.range (nV x.graph)).filter (fun j => decide (Sel V ⟨∅, {j}⟩))).length : ℝ) *
          (((1 : ℕ) : ℝ) / ((x.k + 1 : ℕ) : ℝ)) +
        (((edgesOK x.graph).filter (fun e => decide (Sel V
          ⟨(edgeSet x.graph e).toFinset, Finset.range (nV x.graph + 1)⟩))).length : ℝ) *
          (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) +
        (([nV x.graph].filter (fun z => decide (Sel V
          ⟨{z}, Finset.range (nV x.graph + 1)⟩))).length : ℝ) *
          (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) := by
  simp only [T, wsum_append, wsum_map_const]

theorem red_correct (x : VertexCoverInstance) : x ∈ VertexCover ↔ Problem.IsYes (red x) := by
  obtain ⟨G, k⟩ := x
  rw [mem_VertexCover_iff_exists_card_le_mk, isYes_iff_exists]
  have hcardV : G.vertices.toFinset.card = nV G := (G.length_distinctVertices).symm
  rw [hcardV]
  by_cases hk : k ≤ nV G
  · have hred : red ⟨G, k⟩ =
        ⟨nV G + 1, (T ⟨G, k⟩).map Prod.fst, (T ⟨G, k⟩).map Prod.snd⟩ := by
      simp [red, hk]
    rw [hred]
    simp only
    rw [zip_T]
    have hWF := wellFormed_red ⟨G, k⟩
    simp only [hk, true_and, hWF]
    rw [← step2, ← step1 (nV G) k (fun e => (edgeSet G e).toFinset)
      (fun e j hj => Finset.mem_range.2 (mem_edgeSet.1 (List.mem_toFinset.1 hj)).1)]
    apply exists_congr
    intro V
    constructor
    · rintro ⟨hV, hA, hB, hC⟩
      refine ⟨hV, ?_⟩
      rw [wsum_T, real_lt, cA_eq]
      refine ⟨hA, ?_, ?_⟩
      · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he
        simpa [sel_range _ _ _ hV] using hB e he
      · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro z hz
        rw [List.mem_singleton] at hz
        subst hz
        simpa [sel_range _ _ _ hV] using hC
    · rintro ⟨hV, hlt⟩
      rw [wsum_T, real_lt, cA_eq] at hlt
      obtain ⟨hA, hB, hC⟩ := hlt
      refine ⟨hV, hA, fun e he hsub => ?_, fun hm => ?_⟩
      · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hB
        exact hB e he (by simpa [sel_range _ _ _ hV] using hsub)
      · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hC
        exact hC _ (List.mem_singleton_self _) (by simpa [sel_range _ _ _ hV] using hm)
  · have hred : red ⟨G, k⟩ = ⟨0, [], []⟩ := by simp [red, hk]
    rw [hred]
    simp only [hk, false_and, false_iff, not_and, not_exists]
    intro _ V hV
    exact absurd hV (by simp)

theorem npHard : NPHard Spec.enc {I | Problem.IsYes I} :=
  VertexCover_npHard.trans ⟨red, red_polyTime, red_correct⟩

end Proof
