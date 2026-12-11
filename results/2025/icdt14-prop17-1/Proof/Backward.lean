import Proof.Correct

/-!
# The reduction from 3-dimensional matching: from a repair to a matching

This is the paper's argument: a cell can only move to its own point or to an adjacent one;
an element point can hold at most its own cell, hence none (`Γ = {0, 3}`); so every cell
moves to a triple point containing its element, and a triple point holding a cell holds
the three cells of its elements. The triple points holding cells form a matching.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A]

instance finMap [Finite A] : Finite (interp.Map A) := FOInterpretation.map_finite interp A

theorem pt_Pe {i : Fin 3} {a : A} (h : K i a) : Pt (Pe i a) := by
  rw [Pe, pt_iff, ptL_iff]
  exact Or.inl ⟨i, rfl, rfl, h⟩

theorem pt_tr_iff (y : Fin 3 → A) :
    Pt (mk .tr y) ↔ TSTrip (y 0) (y 1) (y 2) ∧ ∀ i, K i (y i) := by
  rw [pt_iff, ptL_iff]
  simp

variable [Finite A] [Nonempty A]

theorem matching_of_holds (h : Holds (interp.Map A)) :
    ∃ M : A → A → A → Prop, IsMatchingOn TSXEl TSYEl TSZEl TSTrip M := by
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  have hm' : ∀ a, m ≤ a := hm
  obtain ⟨-, -, -, -, -, -, -, E, hE1, hE2, hE3⟩ := h
  rw [gammaA_eq] at hE2
  rw [tauA_eq hm'] at hE3
  -- every cell moves to its own point or to an adjacent one
  have near : ∀ c, Cell c → vp c = E c ∨ AdjL (vp c).1 (E c).1 (vp c).2 (E c).2 := fun c hc =>
    (dist_le_one hm' _ _).mp (hE3 c (vp c) hc (cell_vp hc).1 (cell_vp hc).2)
  -- no cell stays at its element point
  have hA : ∀ i a, K i a → E (C i a) ≠ Pe i a := by
    intro i a hk heq
    have hsub : {c | Cell c ∧ E c = Pe i a} ⊆ {C i a} := by
      rintro c ⟨hc, hEc⟩
      rw [Set.mem_singleton_iff]
      rcases cell_cases hc with ⟨i', a', hk', rfl⟩ | ⟨a', hc'⟩
      · rcases near _ hc with h | h
        · rw [hEc, vp_C] at h
          simp only [Pe, mk_eq_mk, eT_inj, cst_inj] at h
          rw [h.1, h.2]
        · rw [hEc, vp_C] at h
          simp [Pe, adjL_eT_iff] at h
      · rcases hc' with rfl | rfl | rfl <;> rcases near _ (by assumption) with h | h <;>
          rw [hEc] at h <;> simp [vp, Pe, vt, adjL_gp_iff, adjL_gq_iff] at h
    have hcard : {c | Cell c ∧ E c = Pe i a}.ncard = 1 := by
      have : {c | Cell c ∧ E c = Pe i a} = {C i a} :=
        Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr ⟨cell_C hk, heq⟩)
      rw [this, Set.ncard_singleton]
    have := hE2 (Pe i a) (pt_Pe hk)
    rw [hcard] at this
    simp at this
  -- the cells that can reach a triple point
  have hB : ∀ y : Fin 3 → A, {c | Cell c ∧ E c = mk .tr y} ⊆ Set.range fun i => C i (y i) := by
    rintro y c ⟨hc, hEc⟩
    rcases cell_cases hc with ⟨i', a', hk', rfl⟩ | ⟨a', hc'⟩
    · rcases near _ hc with h | h
      · rw [hEc, vp_C] at h
        simp [Pe] at h
      · rw [hEc, vp_C] at h
        simp only [Pe, mk_fst, mk_snd, adjL_eT_iff, cst_apply, true_and] at h
        exact ⟨i', by rw [h]⟩
    · rcases hc' with rfl | rfl | rfl <;> rcases near _ (by assumption) with h | h <;>
        rw [hEc] at h <;> simp [vp, vt, adjL_gp_iff, adjL_gq_iff] at h
  have hC_inj : ∀ y : Fin 3 → A, Function.Injective fun i => C i (y i) := by
    intro y i j h
    exact (C_eq_C.mp h).1
  -- a triple point holding a cell holds the cells of its three elements
  have hB' : ∀ (y : Fin 3 → A) (c : interp.Map A), Cell c → E c = mk .tr y →
      Pt (mk .tr y) ∧ ∀ j, E (C j (y j)) = mk .tr y := by
    intro y c hc hEc
    have hpt : Pt (mk .tr y) := hEc ▸ hE1 c hc
    refine ⟨hpt, fun j => ?_⟩
    have hne : {c | Cell c ∧ E c = mk .tr y}.ncard ≠ 0 := by
      rw [Ne, Set.ncard_eq_zero]
      exact Set.nonempty_iff_ne_empty.mp ⟨c, hc, hEc⟩
    have h3 : {c | Cell c ∧ E c = mk .tr y}.ncard = 3 := by
      have := hE2 _ hpt
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      omega
    have heq := Set.eq_of_subset_of_ncard_le (hB y)
      (by rw [h3, Set.ncard_range_of_injective (hC_inj y)]; simp)
    have hmem : C j (y j) ∈ Set.range fun i => C i (y i) := ⟨j, rfl⟩
    rw [← heq] at hmem
    exact hmem.2
  -- every element is covered by a full triple point
  have hK1 : ∀ i a, K i a → ∃ y : Fin 3 → A, Pt (mk .tr y) ∧ y i = a ∧
      ∀ j, E (C j (y j)) = mk .tr y := by
    intro i a hk
    have hc := cell_C hk
    obtain ⟨t, y, hy⟩ := mk_cases (E (C i a))
    rcases near _ hc with h | h
    · exact absurd h.symm (by rw [vp_C]; exact hA i a hk)
    · rw [vp_C, hy] at h
      simp only [Pe, mk_fst, mk_snd, adjL_eT_iff, cst_apply] at h
      obtain ⟨rfl, hay⟩ := h
      obtain ⟨hpt, hall⟩ := hB' y (C i a) hc hy
      exact ⟨y, hpt, hay.symm, hall⟩
  have hK2 : ∀ (y y' : Fin 3 → A) (i : Fin 3), (∀ j, E (C j (y j)) = mk .tr y) →
      (∀ j, E (C j (y' j)) = mk .tr y') → y i = y' i → y = y' := by
    intro y y' i h h' hi
    have := h i
    rw [hi, h' i] at this
    exact ((mk_eq_mk _ _ _ _).mp this).2.symm
  refine ⟨fun a b c => Pt (mk .tr ![a, b, c]) ∧
    ∀ j, E (C j (![a, b, c] j)) = mk .tr ![a, b, c], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a b c ⟨hpt, -⟩
    rw [pt_tr_iff] at hpt
    obtain ⟨htr, hk⟩ := hpt
    exact ⟨htr, hk 0, hk 1, hk 2⟩
  · intro a ha
    obtain ⟨y, hpt, hya, hall⟩ := hK1 0 a ha
    refine ⟨y 1, y 2, ?_⟩
    subst hya; rw [← tuple_eq]
    exact ⟨hpt, hall⟩
  · intro b hb
    obtain ⟨y, hpt, hyb, hall⟩ := hK1 1 b hb
    refine ⟨y 0, y 2, ?_⟩
    subst hyb; rw [← tuple_eq]
    exact ⟨hpt, hall⟩
  · intro c hc
    obtain ⟨y, hpt, hyc, hall⟩ := hK1 2 c hc
    refine ⟨y 0, y 1, ?_⟩
    subst hyc; rw [← tuple_eq]
    exact ⟨hpt, hall⟩
  · intro x y z y' z' h h'
    have := hK2 _ _ 0 h.2 h'.2 rfl
    exact ⟨congrFun this 1, congrFun this 2⟩
  · intro x y z x' z' h h'
    have := hK2 _ _ 1 h.2 h'.2 rfl
    exact ⟨congrFun this 0, congrFun this 2⟩
  · intro x y z x' y' h h'
    have := hK2 _ _ 2 h.2 h'.2 rfl
    exact ⟨congrFun this 0, congrFun this 1⟩

end Proof
