import Proof.HardDefs

open Cslib.Complexity Problem

namespace Hard

theorem mem_adom {I : DBInstance} {v : ℕ} : v ∈ adom I ↔ ∃ f ∈ I, v ∈ f.2 := by
  simp [adom]

theorem mem_mapInst {h : ℕ → ℕ} {I : DBInstance} {f : Fact} :
    f ∈ mapInst h I ↔ ∃ g ∈ I, (g.1, g.2.map h) = f := by
  simp [mapInst]

theorem mem_tFacts {G : Graph} {E W e : ℕ} {f : Fact} : f ∈ tFacts G E W e ↔
    (∃ v ∈ G.vertices, f = (W, [tg e v])) ∨ (∃ v ∈ G.vertices, f = (tg e (v+1), [tg e v])) ∨
    (∃ u ∈ G.vertices, ∃ v ∈ G.vertices, G.toSimpleGraph.Adj u v ∧
      f = (E, [tg e u, tg e v])) := by
  simp only [tFacts, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    Graph.adjBool_eq_true_iff]
  constructor
  · rintro ((⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨u, hu, v, ⟨hv, hadj⟩, rfl⟩)
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
    · exact Or.inr (Or.inr ⟨u, hu, v, hv, hadj, rfl⟩)
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨u, hu, v, hv, hadj, rfl⟩)
    · exact Or.inl (Or.inl ⟨v, hv, rfl⟩)
    · exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
    · exact Or.inr ⟨u, hu, v, ⟨hv, hadj⟩, rfl⟩

theorem mem_sFacts {k E W e : ℕ} {f : Fact} : f ∈ sFacts k E W e ↔
    (∃ i < k, f = (W, [tg e i])) ∨
    (∃ i < k, ∃ j < k, i ≠ j ∧ f = (E, [tg e i, tg e j])) := by
  simp only [sFacts, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, j, hj, Ne.symm hij, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, hij, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, j, ⟨hj, Ne.symm hij⟩, rfl⟩

theorem mem_marks {k : ℕ} {f : Fact} : f ∈ marks k ↔ ∃ i < k, f = (tg 2 (i+1), [tg 3 i]) := by
  simp only [marks, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

theorem clampK_eq (G : Graph) (k : ℕ) : clampK G k = min k (G.vertices.length + 1) := by
  unfold clampK
  generalize G.vertices.length + 1 = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n < k
    · simp [h]; omega
    · simp [h]; omega

/-- Cliques as maps from indices. -/
theorem clique_iff (G : Graph) (k : ℕ) : (⟨G, k⟩ : CliqueInstance) ∈ Clique ↔
    ∃ c : ℕ → ℕ, (∀ i < k, c i ∈ G.vertices) ∧
      ∀ i < k, ∀ j < k, i ≠ j → G.toSimpleGraph.Adj (c i) (c j) := by
  rw [mem_Clique_iff_mk]
  constructor
  · rintro ⟨S, hS, hcl⟩
    have hcard : S.card = k := hcl.card_eq
    let e := S.orderIsoOfFin hcard
    refine ⟨fun i => if h : i < k then (e ⟨i, h⟩ : ℕ) else 0, fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · simp only [hi, dite_true]
      exact hS _ (e ⟨i, hi⟩).2
    · simp only [hi, hj, dite_true]
      apply hcl.isClique (e ⟨i, hi⟩).2 (e ⟨j, hj⟩).2
      intro heq
      have := e.injective (Subtype.ext heq)
      simp at this
      exact hij this
  · rintro ⟨c, hc, hadj⟩
    refine ⟨(Finset.range k).image c, ?_, ?_⟩
    · intro v hv
      simp only [Finset.mem_image, Finset.mem_range] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      exact hc i hi
    · have hinj : Set.InjOn c (Finset.range k : Set ℕ) := by
        intro i hi j hj hij
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        by_contra hne
        exact (hadj i hi j hj hne).ne hij
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hx hy
        obtain ⟨i, hi, rfl⟩ := hx
        obtain ⟨j, hj, rfl⟩ := hy
        exact hadj i hi j hj (fun h => hxy (h ▸ rfl))
      · rw [Finset.card_image_of_injOn hinj, Finset.card_range]

theorem clique_clamp (G : Graph) (k : ℕ) : (⟨G, k⟩ : CliqueInstance) ∈ Clique ↔
    (⟨G, clampK G k⟩ : CliqueInstance) ∈ Clique := by
  rw [clampK_eq]
  by_cases h : k ≤ G.vertices.length + 1
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega)]
    have h1 : ∀ k', (⟨G, k'⟩ : CliqueInstance) ∈ Clique → k' ≤ G.vertices.length := fun k' hk' =>
      (Graph.le_card_of_mem_Clique hk').trans (List.toFinset_card_le _)
    constructor
    · intro hk; have := h1 _ hk; omega
    · intro hk; have := h1 _ hk; omega

end Hard
