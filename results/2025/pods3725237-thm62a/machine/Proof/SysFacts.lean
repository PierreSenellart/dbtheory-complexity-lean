import Proof.Reduction

/-!
# Facts about the patterns of a system: letters, lengths, non-emptiness
-/

namespace Proof

namespace Sys

variable {S : Sys}

open Sym

/-- All letters of a pattern are in the alphabet. -/
def PatOk (S : Sys) (pat : S.Pat) : Prop :=
  ∀ s ∈ pat, (∀ x ∈ s.1, x ∈ S.alph) ∧ (∀ x ∈ s.2, x ∈ S.alph)

theorem alph_start : (Sym.start : Sym S.C) ∈ S.alph := by simp [alph]
theorem alph_stop : (Sym.stop : Sym S.C) ∈ S.alph := by simp [alph]
theorem alph_sep : (Sym.sep : Sym S.C) ∈ S.alph := by simp [alph]
theorem alph_bit {j : ℕ} {b : Bool} (h : j < S.m) : (Sym.bit j b : Sym S.C) ∈ S.alph :=
  S.mem_alph.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, h, b, rfl⟩))))
theorem alph_dollar {j : ℕ} (h : j < S.m) : (Sym.dollar j : Sym S.C) ∈ S.alph :=
  S.mem_alph.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, h, rfl⟩)))))
theorem alph_cell {c : S.C} (h : c ∈ S.cells) : (Sym.cell c : Sym S.C) ∈ S.alph :=
  S.mem_alph.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, h, rfl⟩)))))

theorem alph_of_bitsL {x : Sym S.C} (h : x ∈ S.bitsL) : x ∈ S.alph := by
  obtain ⟨j, hj, b, rfl⟩ := S.mem_bitsL.1 h; exact alph_bit hj
theorem alph_of_cellsL {x : Sym S.C} (h : x ∈ S.cellsL) : x ∈ S.alph := by
  obtain ⟨c, hc, rfl⟩ := S.mem_cellsL.1 h; exact alph_cell hc
theorem alph_of_notIn {l : List (Sym S.C)} {x : Sym S.C} (h : x ∈ S.notIn l) : x ∈ S.alph :=
  (S.mem_notIn.1 h).1
theorem alph_of_filter_cells {p : S.C → Bool} {x : Sym S.C}
    (h : x ∈ (S.cells.filter p).map Sym.cell) : x ∈ S.alph := by
  simp only [List.mem_map, List.mem_filter] at h
  obtain ⟨c, ⟨hc, -⟩, rfl⟩ := h; exact alph_cell hc
theorem alph_of_bitPair {j : ℕ} (hj : j < S.m) {x : Sym S.C} (h : x ∈ S.bitPair j) : x ∈ S.alph := by
  obtain ⟨b, rfl⟩ := S.mem_bitPair.1 h; exact alph_bit hj
theorem alph_of_bitsOf {a : ℕ} {x : Sym S.C} (h : x ∈ S.bitsOf a) : x ∈ S.alph :=
  alph_of_bitsL (S.bitsOf_subset_bitsL a x h)

theorem patOk_two {A B : List (Sym S.C)} (hA : ∀ x ∈ A, x ∈ S.alph) (hB : ∀ x ∈ B, x ∈ S.alph) :
    PatOk S [(A, []), (B, [])] := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> exact ⟨by assumption, by simp⟩

theorem patOk_of_bc {pat : S.Pat}
    (h : ∀ s ∈ pat, ∀ x, x ∈ s.1 ∨ x ∈ s.2 → x ∈ S.bitsL ∨ x ∈ S.cellsL) : PatOk S pat := by
  intro s hs
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases h s hs x (Or.inl hx) with h | h
    · exact alph_of_bitsL h
    · exact alph_of_cellsL h
  · rcases h s hs x (Or.inr hx) with h | h
    · exact alph_of_bitsL h
    · exact alph_of_cellsL h

theorem patOk_f1 (hm : 1 ≤ S.m) : ∀ pat ∈ S.f1Pats, PatOk S pat := by
  intro pat hpat
  simp only [f1Pats, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range] at hpat
  rcases hpat with (rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩
  · exact patOk_two (by simp [alph_start]) (fun x hx => alph_of_notIn hx)
  · exact patOk_two (fun x hx => alph_of_bitPair (by omega) hx) (fun x hx => alph_of_notIn hx)
  · exact patOk_two (fun x hx => alph_of_cellsL hx) (fun x hx => alph_of_notIn hx)
  · exact patOk_two (by simp [alph_sep]) (fun x hx => alph_of_notIn hx)
  · exact patOk_two (fun x hx => alph_of_bitPair (by omega) hx) (fun x hx => alph_of_notIn hx)

theorem patOk_f4a {i : ℕ} (hi : i < S.m) (x : Bool) : PatOk S (S.f4aPat i x) := by
  apply patOk_of_bc
  intro s hs y hy
  simp only [f4aPat, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with ⟨j', hj', rfl⟩ | rfl | rfl | rfl
  · simp only [List.mem_singleton, List.not_mem_nil, or_false] at hy
    subst hy; exact Or.inl (S.bit_mem_bitsL (by omega))
  · simp only [List.mem_singleton] at hy
    rcases hy with rfl | hy
    · exact Or.inl (S.bit_mem_bitsL hi)
    · exact Or.inl hy
  · exact hy.symm.imp id id |>.symm |> fun h => h.elim (fun h => Or.inr h) (fun h => Or.inl h)
  · simp only [List.mem_singleton, List.not_mem_nil, or_false] at hy
    subst hy; exact Or.inl (S.bit_mem_bitsL hi)

theorem patOk_f4b {j i : ℕ} (hj : j < i) (hi : i < S.m) (x : Bool) : PatOk S (S.f4bPat j i x) := by
  apply patOk_of_bc
  intro s hs y hy
  simp only [f4bPat, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · simp only [List.mem_singleton] at hy
    rcases hy with rfl | hy
    · exact Or.inl (S.bit_mem_bitsL (by omega))
    · exact Or.inl hy
  · simp only [List.mem_singleton] at hy
    rcases hy with rfl | hy
    · exact Or.inl (S.bit_mem_bitsL hi)
    · exact Or.inl hy
  · exact hy.elim (fun h => Or.inr h) (fun h => Or.inl h)
  · simp only [List.mem_singleton, List.not_mem_nil, or_false] at hy
    subst hy; exact Or.inl (S.bit_mem_bitsL hi)

theorem patOk_f4c (hm : 1 ≤ S.m) : PatOk S S.f4cPat := by
  apply patOk_of_bc
  intro s hs y hy
  simp only [f4cPat, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with ⟨j', hj', rfl⟩ | rfl | rfl
  · simp only [List.mem_singleton, List.not_mem_nil, or_false] at hy
    subst hy; exact Or.inl (S.bit_mem_bitsL hj')
  · simp only [List.not_mem_nil, or_false] at hy
    exact Or.inr hy
  · simp only [List.not_mem_nil, or_false] at hy
    obtain ⟨b, rfl⟩ := S.mem_bitPair.1 hy
    exact Or.inl (S.bit_mem_bitsL hm)

theorem patOk_F (hm : 1 ≤ S.m) : ∀ pat ∈ S.Fpats, PatOk S pat := by
  intro pat hpat
  simp only [Fpats, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
    at hpat
  rcases hpat with (((h | rfl | rfl) | h) | ⟨x, hx, rfl⟩) | h
  · exact patOk_f1 hm pat h
  · intro s hs
    simp only [f2Pat, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨by simp [alph_start, alph_sep], fun x hx => alph_of_bitsL hx⟩
    · refine ⟨fun x hx => ?_, by simp⟩
      obtain ⟨j, hj, rfl⟩ := S.mem_onesL.1 hx; exact alph_bit hj
  · intro s hs
    simp only [f3Pat, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · refine ⟨fun x hx => ?_, fun x hx => alph_of_bitsL hx⟩
      obtain ⟨j, hj, rfl⟩ := S.mem_zerosL.1 hx; exact alph_bit hj
    · exact ⟨fun x hx => alph_of_cellsL hx, by simp⟩
    · exact ⟨by simp [alph_sep, alph_stop], by simp⟩
  · simp only [f4Pats, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with (⟨i, hi, rfl | rfl⟩ | ⟨i, hi, j, hj, rfl | rfl⟩) | rfl
    · exact patOk_f4a hi _
    · exact patOk_f4a hi _
    · exact patOk_f4b hj hi _
    · exact patOk_f4b hj hi _
    · exact patOk_f4c hm
  · intro s hs
    simp only [f5Pat, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨by simp [alph_cell hx], fun x hx => alph_of_bitsL hx⟩
    · exact ⟨fun x hx => alph_of_filter_cells hx, by simp⟩
  · simp only [f6Pats, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨by simp [alph_start, alph_sep], fun x hx => alph_of_bitsL hx⟩
      · exact ⟨fun x hx => alph_of_filter_cells hx, by simp⟩
    · exact patOk_two (fun x hx => alph_of_filter_cells hx) (by simp [alph_sep, alph_stop])

theorem patOk_G {j : ℕ} (hj : j < S.m) : ∀ pat ∈ S.Gpats j, PatOk S pat := by
  intro pat hpat
  simp only [Gpats, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hpat
  obtain ⟨x, hx, hpat⟩ := hpat
  have hgen : ∀ b, PatOk S (S.gPat j x b) := by
    intro b s hs
    have hbad : ∀ y ∈ S.badL x, y ∈ S.alph := fun y hy => alph_of_filter_cells hy
    have hns : ∀ y ∈ S.nonSep, y ∈ S.alph := fun y hy => (S.mem_nonSep.1 hy).1
    unfold gPat at hs
    split_ifs at hs with h0
    · subst h0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by simp [alph_bit hj], fun y hy => alph_of_bitsL hy⟩
      · exact ⟨by simp [alph_cell hx], hns⟩
      · exact ⟨by simp [alph_sep], hns⟩
      · exact ⟨by simp [alph_bit hj], fun y hy => alph_of_bitsL hy⟩
      · exact ⟨hbad, by simp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨fun y hy => alph_of_bitPair (by omega) hy, fun y hy => alph_of_bitsL hy⟩
      · exact ⟨by simp [alph_bit hj], fun y hy => alph_of_bitsL hy⟩
      · exact ⟨by simp [alph_cell hx], hns⟩
      · exact ⟨by simp [alph_sep], hns⟩
      · exact ⟨by simp [alph_bit hj], fun y hy => alph_of_bitsL hy⟩
      · exact ⟨hbad, by simp⟩
  rcases hpat with rfl | rfl
  · exact hgen false
  · exact hgen true

theorem patOk_L (hm : 1 ≤ S.m) {j : ℕ} (hj : j < S.m) : ∀ pat ∈ S.Lpats j, PatOk S pat := by
  intro pat hpat
  simp only [Lpats, List.mem_append, List.mem_singleton] at hpat
  rcases hpat with (h | h) | rfl
  · exact patOk_F hm pat h
  · exact patOk_G hj pat h
  · intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact ⟨by simp [alph_dollar hj], by simp⟩

theorem patOk_K (hG : Good S) : PatOk S S.Kpat := by
  have hc0 : ∀ y ∈ S.c0bitsL, y ∈ S.alph := fun y hy => S.alph_of_c0bitsL hy
  have hmid : ∀ y ∈ S.midL, y ∈ S.alph := fun y hy => S.alph_of_midL hy
  intro s hs
  simp only [Kpat, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with (rfl | hs) | rfl | rfl | rfl
  · exact ⟨by simp [alph_start], hc0⟩
  · simp only [initPat, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_singleton] at hs
    obtain ⟨⟨D, i⟩, hDi, (⟨l, hl, rfl⟩ | rfl)⟩ := hs
    · exact ⟨by simp [alph_of_bitsOf hl], by simp⟩
    · refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · simp only [List.mem_map] at hy
        obtain ⟨c, hc, rfl⟩ := hy
        rw [List.mem_zipIdx_iff_getElem?] at hDi
        have hi : i < S.initSets.length := by
          by_contra hcon; push Not at hcon; simp [List.getElem?_eq_none hcon] at hDi
        have hD : S.initSets[i] = D := by simpa [List.getElem?_eq_getElem hi] using hDi
        exact alph_cell (hG.initSets_cells _ (hD ▸ List.getElem_mem hi) c hc)
      · simp only at hy
        split_ifs at hy
        · exact hc0 y hy
        · simp at hy
  · exact ⟨by simp [alph_sep], hmid⟩
  · exact ⟨fun y hy => alph_of_filter_cells hy, by simp⟩
  · exact ⟨by simp [alph_stop], by simp⟩

/-! ### Lengths -/

theorem length_le_F (hm : 1 ≤ S.m) : ∀ pat ∈ S.Fpats, 2 ≤ pat.length ∧ pat.length ≤ S.m + 2 := by
  intro pat hpat
  simp only [Fpats, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
    at hpat
  rcases hpat with (((h | rfl | rfl) | h) | ⟨x, -, rfl⟩) | h
  · simp only [f1Pats, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at h
    rcases h with (rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩ <;> simp
  · simp [f2Pat]
  · simp [f3Pat]; omega
  · simp only [f4Pats, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with (⟨i, hi, rfl | rfl⟩ | ⟨i, hi, j, hj, rfl | rfl⟩) | rfl <;>
      simp [f4aPat, f4bPat, f4cPat] <;> omega
  · simp [f5Pat]
  · simp only [f6Pats, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp

theorem length_le_G {j : ℕ} : ∀ pat ∈ S.Gpats j, 2 ≤ pat.length ∧ pat.length ≤ 6 := by
  intro pat hpat
  simp only [Gpats, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hpat
  obtain ⟨x, -, rfl | rfl⟩ := hpat <;> unfold gPat <;> split_ifs <;> simp

theorem length_initPat : S.initPat.length = S.initSets.length * (S.m + 1) := by
  simp only [initPat, List.length_flatMap, List.length_append, List.length_map, length_bitsOf,
    List.length_singleton]
  simp

theorem length_Kpat : S.Kpat.length = S.initSets.length * (S.m + 1) + 4 := by
  simp [Kpat, length_initPat]

end Sys

end Proof
