import Proof.Walk

/-! # A vertex cover gives a small contingency set -/

namespace Red
open Problem

section
variable {N : ℕ} {P : List (ℕ × ℕ)}

/-- The facts removed in gadget `j`, depending on whether its source is in the cover. -/
def T (N : ℕ) (P : List (ℕ × ℕ)) (C : Finset ℕ) (j : ℕ) : Finset Fact :=
  if src P j ∈ C then {gf N j 0 .e 3, gf N j 7 .e 3, gf N j 8 .d 9}
  else {Bin N P j, gf N j 3 .f 4, gf N j 6 .b 7}

/-- The contingency set built from a cover `C`. -/
def cont (N : ℕ) (P : List (ℕ × ℕ)) (C : Finset ℕ) : Finset Fact :=
  ((Finset.range N).filter (· ∈ C)).image A ∪ (Finset.range P.length).biUnion (T N P C)

theorem A_mem_cont {C : Finset ℕ} {p : ℕ} (hp : p < N) (hC : p ∈ C) : A p ∈ cont N P C :=
  Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, by simp [hp, hC], rfl⟩)

theorem T_sub_cont {C : Finset ℕ} {j : ℕ} (hj : j < P.length) {f : Fact} (h : f ∈ T N P C j) :
    f ∈ cont N P C :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, h⟩)

theorem in_cont_of_src {C : Finset ℕ} {j : ℕ} (hj : j < P.length) (hs : src P j ∈ C) :
    gf N j 0 .e 3 ∈ cont N P C ∧ gf N j 7 .e 3 ∈ cont N P C ∧ gf N j 8 .d 9 ∈ cont N P C := by
  refine ⟨T_sub_cont hj ?_, T_sub_cont hj ?_, T_sub_cont hj ?_⟩ <;> simp [T, hs]

theorem in_cont_of_not_src {C : Finset ℕ} {j : ℕ} (hj : j < P.length) (hs : src P j ∉ C) :
    Bin N P j ∈ cont N P C ∧ gf N j 3 .f 4 ∈ cont N P C ∧ gf N j 6 .b 7 ∈ cont N P C := by
  refine ⟨T_sub_cont hj ?_, T_sub_cont hj ?_, T_sub_cont hj ?_⟩ <;> simp [T, hs]

theorem card_cont (C : Finset ℕ) : (cont N P C).card ≤ C.card + 3 * P.length := by
  unfold cont
  refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
  · exact Finset.card_image_le.trans (Finset.card_le_card (fun p hp => (Finset.mem_filter.1 hp).2))
  · refine Finset.card_biUnion_le.trans ?_
    calc ∑ j ∈ Finset.range P.length, (T N P C j).card
        ≤ ∑ _j ∈ Finset.range P.length, 3 := Finset.sum_le_sum fun j _ => by
          unfold T; split <;> exact Finset.card_le_three
      _ = 3 * P.length := by simp [mul_comm]

theorem cont_sub (hv : Valid N P) (C : Finset ℕ) : cont N P C ⊆ db N P := by
  intro f hf
  rcases Finset.mem_union.1 hf with h | h
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
    exact A_mem (Finset.mem_range.1 (Finset.mem_filter.1 hp).1)
  · obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.1 h
    rw [Finset.mem_range] at hj
    unfold T at h
    split at h <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h <;>
      rcases h with rfl | rfl | rfl
    all_goals first
      | exact Bin_mem hv hj
      | exact gf_mem hv hj (by simp)

theorem not_sat_cont (hv : Valid N P) {C : Finset ℕ}
    (hC : ∀ j < P.length, src P j ∈ C ∨ dst P j ∈ C) :
    ¬ Satisfies (db N P \ cont N P C) := by
  rw [satisfies_iff]
  simp only [Finset.mem_sdiff]
  rintro (⟨u, v₁, v₂, v₃, v₄, h₁, h₂, h₃, h₄⟩ | ⟨u, v₁, v₂, h₁, h₂⟩ | ⟨u, v₁, v₂, h₁, h₂⟩)
  · -- abcd
    rcases mem_a.1 h₁.1 with ⟨p, hp, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    · rcases (mem_b hv).1 h₂.1 with ⟨j, hj, hpj, rfl⟩ | ⟨j, hj, hpj, rfl⟩ | ⟨j, hj, hpj, rfl⟩
      · have : p = src P j := by omega
        subst this
        by_cases hs : src P j ∈ C
        · exact h₁.2 (A_mem_cont hp hs)
        · exact h₂.2 (by simpa [Bin] using (in_cont_of_not_src hj hs).1)
      · have : p = dst P j := by omega
        subst this
        by_cases hd : dst P j ∈ C
        · exact h₁.2 (A_mem_cont hp hd)
        · have hs : src P j ∈ C := (hC j hj).resolve_right hd
          rcases mem_c.1 h₃.1 with ⟨j', hj', ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
          · bo
          · bo
          · have : j' = j := by bo
            subst this
            rcases mem_d.1 h₄.1 with ⟨j'', hj'', ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
            · bo
            · have : j'' = j' := by bo
              subst this
              exact h₄.2 (by simpa [gf] using (in_cont_of_src hj hs).2.2)
      · have := (hv j hj).1
        bo
    · rcases (mem_b hv).1 h₂.1 with ⟨j', hj', h, rfl⟩ | ⟨j', hj', h, rfl⟩ | ⟨j', hj', h, rfl⟩
      · have := (hv j' hj').1
        bo
      · have := (hv j' hj').2
        bo
      · have : j' = j := by bo
        subst this
        by_cases hs : src P j' ∈ C
        · rcases mem_c.1 h₃.1 with ⟨j'', hj'', ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
          · bo
          · have : j'' = j' := by bo
            subst this
            rcases mem_d.1 h₄.1 with ⟨j₃, hj₃, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
            · bo
            · have : j₃ = j'' := by bo
              subst this
              exact h₄.2 (by simpa [gf] using (in_cont_of_src hj hs).2.2)
          · bo
        · exact h₂.2 (by simpa [gf] using (in_cont_of_not_src hj hs).2.2)
  · -- be
    rcases (mem_b hv).1 h₁.1 with ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    · rcases mem_e.1 h₂.1 with ⟨j', hj', ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
      · have : j' = j := by bo
        subst this
        by_cases hs : src P j' ∈ C
        · exact h₂.2 (by simpa [gf] using (in_cont_of_src hj hs).1)
        · exact h₁.2 (by simpa [Bin] using (in_cont_of_not_src hj hs).1)
      · bo
    · rcases mem_e.1 h₂.1 with ⟨j', hj', ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
      · bo
      · bo
    · rcases mem_e.1 h₂.1 with ⟨j', hj', ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
      · bo
      · have : j' = j := by bo
        subst this
        by_cases hs : src P j' ∈ C
        · exact h₂.2 (by simpa [gf] using (in_cont_of_src hj hs).2.1)
        · exact h₁.2 (by simpa [gf] using (in_cont_of_not_src hj hs).2.2)
  · -- ef
    rcases mem_e.1 h₁.1 with ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · by_cases hs : src P j ∈ C
      · exact h₁.2 (by simpa [gf] using (in_cont_of_src hj hs).1)
      · rcases mem_f.1 h₂.1 with ⟨j', hj', h, rfl⟩
        have : j' = j := by bo
        subst this
        exact h₂.2 (by simpa [gf] using (in_cont_of_not_src hj hs).2.1)
    · by_cases hs : src P j ∈ C
      · exact h₁.2 (by simpa [gf] using (in_cont_of_src hj hs).2.1)
      · rcases mem_f.1 h₂.1 with ⟨j', hj', h, rfl⟩
        have : j' = j := by bo
        subst this
        exact h₂.2 (by simpa [gf] using (in_cont_of_not_src hj hs).2.1)

theorem yes_of_cover (hv : Valid N P) {C : Finset ℕ} {k : ℕ} (hk : C.card ≤ k)
    (hC : ∀ j < P.length, src P j ∈ C ∨ dst P j ∈ C) :
    IsYes ⟨db N P, k + 3 * P.length⟩ :=
  ⟨cont N P C, cont_sub hv C, (card_cont C).trans (show _ ≤ k + 3 * P.length by omega), not_sat_cont hv hC⟩

end

end Red
