import Proof.Cover

/-! # A small contingency set gives a vertex cover -/

namespace Red
open Problem

section
variable {N : ℕ} {P : List (ℕ × ℕ)}

/-- The gadget owning a fact (`0` for vertex facts, `j + 1` for gadget `j`), read off its head. -/
def owner (N : ℕ) (f : Fact) : ℕ := if f.2.2 < 2 * N then 0 else (f.2.2 - 2 * N) / 11 + 1

theorem owner_A {p : ℕ} (hp : p < N) : owner N (A p) = 0 := by
  unfold owner; split <;> simp only [A] at * ; omega

theorem owner_base_add {w : ℕ} {x : Letter} {j r : ℕ} (hr : r ≤ 10) :
    owner N (w, x, base N j + r) = j + 1 := by
  unfold owner; split <;> simp only [base] at * <;> omega

theorem owner_base {w : ℕ} {x : Letter} {j : ℕ} : owner N (w, x, base N j) = j + 1 := by
  unfold owner; split <;> simp only [base] at * <;> omega

theorem card_ge_of_list {X : Finset Fact} (l : List Fact) (hnd : l.Nodup) (hsub : ∀ y ∈ l, y ∈ X) :
    l.length ≤ X.card := by
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card fun y hy => hsub y (List.mem_toFinset.1 hy)

variable {D' : Finset Fact}

theorem card3 {j : ℕ} {y₁ y₂ y₃ : Fact} (h₁ : y₁ ∈ D') (h₂ : y₂ ∈ D') (h₃ : y₃ ∈ D')
    (ho : owner N y₁ = j + 1 ∧ owner N y₂ = j + 1 ∧ owner N y₃ = j + 1)
    (hnd : [y₁, y₂, y₃].Nodup) :
    3 ≤ (D'.filter (owner N · = j + 1)).card :=
  card_ge_of_list [y₁, y₂, y₃] hnd (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_filter]
    rintro y (rfl | rfl | rfl) <;> simp_all)

theorem card4 {j : ℕ} {y₁ y₂ y₃ y₄ : Fact} (h₁ : y₁ ∈ D') (h₂ : y₂ ∈ D') (h₃ : y₃ ∈ D')
    (h₄ : y₄ ∈ D')
    (ho : owner N y₁ = j + 1 ∧ owner N y₂ = j + 1 ∧ owner N y₃ = j + 1 ∧ owner N y₄ = j + 1)
    (hnd : [y₁, y₂, y₃, y₄].Nodup) :
    4 ≤ (D'.filter (owner N · = j + 1)).card :=
  card_ge_of_list [y₁, y₂, y₃, y₄] hnd (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_filter]
    rintro y (rfl | rfl | rfl | rfl) <;> simp_all)

section hits
variable (hns : ¬ Satisfies (db N P \ D'))
include hns

theorem hit_be {u v w : ℕ} (h₁ : (u, .b, v) ∈ db N P) (h₂ : (v, .e, w) ∈ db N P) :
    (u, .b, v) ∈ D' ∨ (v, .e, w) ∈ D' := by
  by_contra h
  push Not at h
  exact hns (sat_be (Finset.mem_sdiff.2 ⟨h₁, h.1⟩) (Finset.mem_sdiff.2 ⟨h₂, h.2⟩))

theorem hit_ef {u v w : ℕ} (h₁ : (u, .e, v) ∈ db N P) (h₂ : (v, .f, w) ∈ db N P) :
    (u, .e, v) ∈ D' ∨ (v, .f, w) ∈ D' := by
  by_contra h
  push Not at h
  exact hns (sat_ef (Finset.mem_sdiff.2 ⟨h₁, h.1⟩) (Finset.mem_sdiff.2 ⟨h₂, h.2⟩))

theorem hit_abcd {u v₁ v₂ v₃ v₄ : ℕ} (h₁ : (u, .a, v₁) ∈ db N P) (h₂ : (v₁, .b, v₂) ∈ db N P)
    (h₃ : (v₂, .c, v₃) ∈ db N P) (h₄ : (v₃, .d, v₄) ∈ db N P) :
    (u, .a, v₁) ∈ D' ∨ (v₁, .b, v₂) ∈ D' ∨ (v₂, .c, v₃) ∈ D' ∨ (v₃, .d, v₄) ∈ D' := by
  by_contra h
  push Not at h
  exact hns (sat_abcd (Finset.mem_sdiff.2 ⟨h₁, h.1⟩) (Finset.mem_sdiff.2 ⟨h₂, h.2.1⟩)
    (Finset.mem_sdiff.2 ⟨h₃, h.2.2.1⟩) (Finset.mem_sdiff.2 ⟨h₄, h.2.2.2⟩))

/-- Lower bound on the number of removed facts of gadget `j`. -/
theorem card_gadget (hv : Valid N P) {j : ℕ} (hj : j < P.length) :
    3 + (if A (src P j) ∉ D' ∧ A (dst P j) ∉ D' then 1 else 0) ≤
      (D'.filter (owner N · = j + 1)).card := by
  have hs := (hv j hj).1
  have hd := (hv j hj).2
  have g := fun {r x r'} h => gf_mem (N := N) (P := P) hv hj (r := r) (x := x) (r' := r') h
  -- the seven matches of the gadget
  have H1 := hit_abcd hns (A_mem hs) (Bin_mem hv hj) (g (r := 0) (x := .c) (r' := 1) (by simp))
    (g (r := 1) (x := .d) (r' := 2) (by simp))
  have H2 := hit_abcd hns (g (r := 5) (x := .a) (r' := 6) (by simp))
    (g (r := 6) (x := .b) (r' := 7) (by simp)) (g (r := 7) (x := .c) (r' := 8) (by simp))
    (g (r := 8) (x := .d) (r' := 9) (by simp))
  have H3 := hit_abcd hns (A_mem hd) (Bout_mem hv hj) (g (r := 10) (x := .c) (r' := 8) (by simp))
    (g (r := 8) (x := .d) (r' := 9) (by simp))
  have H4 := hit_be hns (Bin_mem hv hj) (g (r := 0) (x := .e) (r' := 3) (by simp))
  have H5 := hit_be hns (g (r := 6) (x := .b) (r' := 7) (by simp))
    (g (r := 7) (x := .e) (r' := 3) (by simp))
  have H6 := hit_ef hns (g (r := 0) (x := .e) (r' := 3) (by simp))
    (g (r := 3) (x := .f) (r' := 4) (by simp))
  have H7 := hit_ef hns (g (r := 7) (x := .e) (r' := 3) (by simp))
    (g (r := 3) (x := .f) (r' := 4) (by simp))
  split_ifs with hbad
  · obtain ⟨hAs, hAd⟩ := hbad
    have H1' := H1.resolve_left hAs
    have H3' := H3.resolve_left hAd
    rcases H1' with h₁ | h₁ | h₁ <;> rcases H6 with h₂ | h₂ <;> rcases H5 with h₃ | h₃ <;>
      rcases H3' with h₄ | h₄ | h₄ <;>
      exact card4 h₁ h₂ h₃ h₄
        (by simp [owner_base_add, owner_base]) (by simp)
  · rcases H4 with h₁ | h₁ <;> rcases H7 with h₂ | h₂ <;> rcases H2 with h₃ | h₃ | h₃ | h₃ <;>
      exact card3 h₁ h₂ h₃ (by simp [owner_base_add, owner_base]) (by simp)

/-- **A contingency set of size `k + 3m` yields a vertex cover of size `k`.** -/
theorem cover_of_cont (hv : Valid N P) {k : ℕ} (hcard : D'.card ≤ k + 3 * P.length) :
    ∃ C : Finset ℕ, C.card ≤ k ∧ ∀ j < P.length, src P j ∈ C ∨ dst P j ∈ C := by
  classical
  set m := P.length
  let bad : ℕ → Prop := fun j => A (src P j) ∉ D' ∧ A (dst P j) ∉ D'
  let V := (Finset.range N).filter (fun p => A p ∈ D')
  let Bd := (Finset.range m).filter bad
  refine ⟨V ∪ Bd.image (src P), ?_, ?_⟩
  · -- counting
    have hY : V.card ≤ (D'.filter (owner N · = 0)).card := by
      refine Finset.card_le_card_of_injOn A (fun p hp => ?_) (fun p _ q _ h => ?_)
      · have hp' := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
        exact Finset.mem_coe.2 (Finset.mem_filter.2
          ⟨hp'.2, owner_A (Finset.mem_range.1 hp'.1)⟩)
      · simp only [A, Prod.mk.injEq] at h
        omega
    have hX : ∑ j ∈ Finset.range m, (3 + if bad j then 1 else 0) ≤
        ∑ j ∈ Finset.range m, (D'.filter (owner N · = j + 1)).card :=
      Finset.sum_le_sum fun j hj => card_gadget hns hv (Finset.mem_range.1 hj)
    have hsum : ∑ j ∈ Finset.range m, (3 + if bad j then 1 else 0) = 3 * m + Bd.card := by
      rw [Finset.sum_add_distrib, Finset.sum_boole]
      simp [Bd, mul_comm]
    have hS : ∑ i ∈ Finset.range (m + 1), (D'.filter (owner N · = i)).card ≤ D'.card := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_card fun f hf => by
          obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hf
          exact (Finset.mem_filter.1 hi).1
      · intro i _ i' _ hii'
        exact Finset.disjoint_filter.2 fun f _ h1 h2 => hii' (h1.symm.trans h2)
    rw [Finset.sum_range_succ'] at hS
    have hU := Finset.card_union_le V (Bd.image (src P))
    have hI : (Bd.image (src P)).card ≤ Bd.card := Finset.card_image_le
    omega
  · intro j hj
    by_cases h1 : A (src P j) ∈ D'
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.2
        ⟨Finset.mem_range.2 (hv j hj).1, h1⟩))
    · by_cases h2 : A (dst P j) ∈ D'
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_filter.2
          ⟨Finset.mem_range.2 (hv j hj).2, h2⟩))
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h1, h2⟩, rfl⟩))

end hits

end

end Red
