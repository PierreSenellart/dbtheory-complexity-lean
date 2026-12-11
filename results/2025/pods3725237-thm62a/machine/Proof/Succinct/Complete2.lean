import Proof.Succinct.Complete

/-!
# Completeness: the counters
-/

namespace Proof

namespace Sys

variable {S : Sys}

open Sym

variable {w : List (Sym S.C)}

theorem bitsOf_split (a : ℕ) {i : ℕ} (hi : i < S.m) :
    S.bitsOf a = (List.range i).map (fun j => (Sym.bit j (a.testBit j) : Sym S.C)) ++
      .bit i (a.testBit i) :: (S.bitsOf a).drop (i + 1) := by
  conv_lhs => rw [← List.take_append_drop i (S.bitsOf a)]
  rw [S.bitsOf_drop hi]
  congr 1
  simp only [bitsOf, ← List.map_take, List.take_range, Nat.min_eq_left hi.le]

theorem bitsOf_drop_split (a : ℕ) {j i : ℕ} (hji : j < i) (hi : i < S.m) :
    (S.bitsOf a).drop j = .bit j (a.testBit j) ::
      (((S.bitsOf a).drop (j + 1)).take (i - j - 1) ++ .bit i (a.testBit i) ::
        (S.bitsOf a).drop (i + 1)) := by
  rw [S.bitsOf_drop (by omega)]
  congr 1
  conv_lhs => rw [← List.take_append_drop (i - j - 1) ((S.bitsOf a).drop (j + 1))]
  congr 1
  rw [List.drop_drop, show j + 1 + (i - j - 1) = i by omega, S.bitsOf_drop hi]

theorem mem_bitsL_of_mem_drop_bitsOf {a k : ℕ} {l : List (Sym S.C)} (hl : l <+: (S.bitsOf a).drop k)
    : ∀ x ∈ l, x ∈ S.bitsL := fun x hx =>
  S.bitsOf_subset_bitsL a x (List.mem_of_mem_drop (hl.subset hx))

theorem bitsOf_all_ones : S.bitsOf (2 ^ S.m - 1) =
    (List.range S.m).map (fun j => (Sym.bit j true : Sym S.C)) := by
  simp only [bitsOf]
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  rw [Nat.testBit_two_pow_sub_one]; simp [hj]

theorem pmatch_bits_true (i : ℕ) (rest : S.Pat) (u : List (Sym S.C)) (h : PMatch rest u) :
    PMatch ((List.range i).map (fun j => (([.bit j true] : List (Sym S.C)), ([] : List (Sym S.C))))
      ++ rest) ((List.range i).map (fun j => (Sym.bit j true : Sym S.C)) ++ u) := by
  rw [pmatch_append_iff]
  refine ⟨_, u, rfl, ?_, h⟩
  rw [show (List.range i).map (fun j => (([.bit j true] : List (Sym S.C)), ([] : List (Sym S.C))))
    = ((List.range i).map fun j => (Sym.bit j true : Sym S.C)).map (fun y => ([y], [])) by
      simp [Function.comp_def], pmatch_singletons_iff]

/-- Two consecutive cells of a row have consecutive addresses. -/
theorem KWord.counter (hw : KWord S w) (hm : 1 ≤ S.m) {a a' : ℕ} (ha : a < 2 ^ S.m)
    (ha' : a' < 2 ^ S.m) {c : S.C} (hc : c ∈ S.cells) {r : List (Sym S.C)}
    (h : S.bitsOf a ++ .cell c :: (S.bitsOf a' ++ r) <:+ w) : a + 1 < 2 ^ S.m ∧ a' = a + 1 := by
  have hnoF := fun f (hf : f <:+: S.bitsOf a ++ .cell c :: (S.bitsOf a' ++ r)) =>
    hw.noF f (hf.trans h.isInfix)
  have hlt : a + 1 < 2 ^ S.m := by
    by_contra hcon
    have ha1 : a = 2 ^ S.m - 1 := by omega
    subst ha1
    refine hnoF (S.bitsOf (2 ^ S.m - 1) ++ [.cell c, .bit 0 (a'.testBit 0)]) ?_ S.f4cPat
      (f4_mem_Fpats (by simp [f4Pats])) ?_
    · refine List.IsPrefix.isInfix ⟨(S.bitsOf a').drop 1 ++ r, ?_⟩
      conv_rhs => rw [S.bitsOf_split a' (i := 0) hm]
      simp
    · rw [f4cPat, bitsOf_all_ones]
      apply pmatch_bits_true
      exact pmatch_two_iff.2 ⟨_, S.mem_cellsL.2 ⟨c, hc, rfl⟩, _, S.mem_bitPair.2 ⟨_, rfl⟩, rfl⟩
  refine ⟨hlt, ?_⟩
  by_contra hne
  obtain ⟨i, hi, hbit⟩ : ∃ i < S.m, a'.testBit i ≠ (a + 1).testBit i := by
    by_contra hcon
    push Not at hcon
    exact hne (S.eq_of_testBit_eq_lt ha' hlt hcon)
  by_cases hall : ∀ j < i, a.testBit j = true
  · -- a carry into bit `i`
    rw [testBit_succ_of_all hall] at hbit
    have ha'i : a'.testBit i = a.testBit i := by
      revert hbit; cases a'.testBit i <;> cases a.testBit i <;> simp
    set x := a.testBit i with hx
    have hlow : (List.range i).map (fun j => (Sym.bit j (a.testBit j) : Sym S.C)) =
        (List.range i).map (fun j => (Sym.bit j true : Sym S.C)) := by
      apply List.map_congr_left
      intro j hj
      simp only [List.mem_range] at hj
      rw [hall j hj]
    refine hnoF ((List.range i).map (fun j => (Sym.bit j true : Sym S.C)) ++ .bit i x ::
      ((S.bitsOf a).drop (i + 1) ++ .cell c :: ((List.range i).map
        (fun j => (Sym.bit j (a'.testBit j) : Sym S.C)) ++ [.bit i x]))) ?_ (S.f4aPat i x)
      (f4_mem_Fpats (by
        simp only [f4Pats, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
        left; left; exact ⟨i, hi, by cases x <;> simp⟩)) ?_
    rotate_left
    · rw [f4aPat]
      apply pmatch_bits_true
      refine .cons (by simp) (S.mem_bitsL_of_mem_drop_bitsOf (List.prefix_refl _)) ?_
      refine .cons (S.mem_cellsL.2 ⟨c, hc, rfl⟩) ?_ ?_
      · intro y hy
        simp only [List.mem_map, List.mem_range] at hy
        obtain ⟨j, hj, rfl⟩ := hy
        exact S.bit_mem_bitsL (by omega)
      · exact PMatch.cons (u := []) (v := []) (List.mem_singleton_self _) (by simp) .nil
    · refine List.IsPrefix.isInfix ⟨(S.bitsOf a').drop (i + 1) ++ r, ?_⟩
      conv_rhs => rw [S.bitsOf_split a hi, S.bitsOf_split a' hi, hlow, ← hx, ha'i]
      simp
  · -- no carry into bit `i`
    push Not at hall
    obtain ⟨j, hj, hja⟩ := hall
    have hja' : a.testBit j = false := by simpa using hja
    rw [testBit_succ_of_exists ⟨j, hj, hja'⟩] at hbit
    have ha'i : a'.testBit i = !a.testBit i := by
      revert hbit; cases a'.testBit i <;> cases a.testBit i <;> simp
    set x := a.testBit i with hx
    refine hnoF (.bit j false :: (((S.bitsOf a).drop (j + 1)).take (i - j - 1) ++ .bit i x ::
      ((S.bitsOf a).drop (i + 1) ++ .cell c :: ((List.range i).map
        (fun j => (Sym.bit j (a'.testBit j) : Sym S.C)) ++ [.bit i (!x)])))) ?_ (S.f4bPat j i x)
      (f4_mem_Fpats (by
        simp only [f4Pats, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
        left; right; exact ⟨i, hi, j, hj, by cases x <;> simp⟩)) ?_
    rotate_left
    · rw [f4bPat]
      refine .cons (by simp) (S.mem_bitsL_of_mem_drop_bitsOf (List.take_prefix _ _)) ?_
      refine .cons (by simp) (S.mem_bitsL_of_mem_drop_bitsOf (List.prefix_refl _)) ?_
      refine .cons (S.mem_cellsL.2 ⟨c, hc, rfl⟩) ?_ ?_
      · intro y hy
        simp only [List.mem_map, List.mem_range] at hy
        obtain ⟨j, hj, rfl⟩ := hy
        exact S.bit_mem_bitsL (by omega)
      · exact PMatch.cons (u := []) (v := []) (List.mem_singleton_self _) (by simp) .nil
    · refine ⟨(S.bitsOf a).take j, (S.bitsOf a').drop (i + 1) ++ r, ?_⟩
      have e1 := S.bitsOf_drop_split a hj hi
      rw [hja', ← hx] at e1
      conv_rhs => rw [← List.take_append_drop j (S.bitsOf a), e1, S.bitsOf_split a' hi, ha'i]
      simp

end Sys

end Proof
