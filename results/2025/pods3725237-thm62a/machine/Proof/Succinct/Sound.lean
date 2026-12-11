import Proof.Succinct.Sets

/-!
# The words of valid tables have no error factor
-/

namespace Proof

namespace Sys

variable {S : Sys}

open Sym

theorem gap_nil_iff {α : Type} {u : List α} : (∀ x ∈ u, x ∈ ([] : List α)) ↔ u = [] := by
  constructor
  · intro h; exact List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using h x hx
  · rintro rfl; simp

/-- The shape of the tables considered: rows of `2 ^ m` cells of the system. -/
structure Shape (S : Sys) (B : List (List S.C)) : Prop where
  one_le_m : 1 ≤ S.m
  ne_nil : B ≠ []
  length_eq : ∀ b ∈ B, b.length = 2 ^ S.m
  mem_cells : ∀ b ∈ B, ∀ c ∈ b, c ∈ S.cells

variable {B : List (List S.C)}

theorem Shape.cellAt_lt (hB : Shape S B) {t i : ℕ} {c : S.C} (h : S.cellAt B t i = some c) :
    t < B.length ∧ i < 2 ^ S.m ∧ c ∈ S.cells := by
  obtain ⟨ht, hi, rfl⟩ := (S.cellAt_eq_some).1 h
  have := hB.length_eq _ (List.getElem_mem ht)
  exact ⟨ht, this ▸ hi, hB.mem_cells _ (List.getElem_mem ht) _ (List.getElem_mem hi)⟩

theorem Shape.cellAt_exists (hB : Shape S B) {t i : ℕ} (ht : t < B.length) (hi : i < 2 ^ S.m) :
    ∃ c, S.cellAt B t i = some c := by
  have := hB.length_eq _ (List.getElem_mem ht)
  exact S.cellAt_isSome (by rw [S.getD_eq_getElem' ht, this]; exact hi)

theorem Shape.tail_cases (hB : Shape S B) {t i : ℕ} {c : S.C} (h : S.cellAt B t i = some c) :
    (∃ c', S.cellAt B t (i + 1) = some c' ∧
      S.tailFrom B t (i + 1) = S.bitsOf (i + 1) ++ .cell c' :: S.tailFrom B t (i + 2)) ∨
    (i + 1 = 2 ^ S.m ∧ (S.tailFrom B t (i + 1) = [.stop] ∨
      (t + 1 < B.length ∧ S.tailFrom B t (i + 1) = .sep :: S.tailFrom B (t + 1) 0))) := by
  obtain ⟨ht, hi, -⟩ := hB.cellAt_lt h
  by_cases hi' : i + 1 < 2 ^ S.m
  · obtain ⟨c', hc'⟩ := hB.cellAt_exists ht hi'
    exact Or.inl ⟨c', hc', S.tailFrom_of_lt hc'⟩
  · right
    refine ⟨by omega, ?_⟩
    have hl := hB.length_eq _ (List.getElem_mem ht)
    rw [S.tailFrom_of_ge (by rw [S.getD_eq_getElem' ht, hl]; omega)]
    by_cases ht' : t + 1 < B.length
    · exact Or.inr ⟨ht', S.after_drop_of_lt ht'⟩
    · exact Or.inl (S.after_drop_of_ge (by omega))

theorem Shape.tail_zero (hB : Shape S B) {t : ℕ} (ht : t < B.length) :
    ∃ c, S.cellAt B t 0 = some c ∧ S.tailFrom B t 0 = S.bitsOf 0 ++ .cell c :: S.tailFrom B t 1 := by
  obtain ⟨c, hc⟩ := hB.cellAt_exists ht (Nat.two_pow_pos _)
  exact ⟨c, hc, S.tailFrom_of_lt hc⟩

theorem Shape.bitsOf_eq (hB : Shape S B) (a : ℕ) :
    S.bitsOf a = .bit 0 (a.testBit 0) :: (S.bitsOf a).drop 1 := by
  rw [← S.bitsOf_drop hB.one_le_m]; simp

/-- The letter following a cell. -/
theorem Shape.after_cell (hB : Shape S B) {t i : ℕ} {c : S.C} (h : S.cellAt B t i = some c)
    {y : Sym S.C} {r : List (Sym S.C)} (hy : S.tailFrom B t (i + 1) = y :: r) :
    (∃ b c', y = .bit 0 b ∧ S.cellAt B t (i + 1) = some c' ∧
      r = (S.bitsOf (i + 1)).drop 1 ++ .cell c' :: S.tailFrom B t (i + 2)) ∨
    ((y = .sep ∨ y = .stop) ∧ i + 1 = 2 ^ S.m) := by
  rcases hB.tail_cases h with ⟨c', hc', he⟩ | ⟨hi, he | ⟨-, he⟩⟩
  · rw [he, hB.bitsOf_eq] at hy
    simp only [List.cons_append, List.cons.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy
    exact Or.inl ⟨_, c', rfl, hc', rfl⟩
  · rw [he] at hy; simp only [List.cons.injEq] at hy; exact Or.inr ⟨Or.inr hy.1.symm, hi⟩
  · rw [he] at hy; simp only [List.cons.injEq] at hy; exact Or.inr ⟨Or.inl hy.1.symm, hi⟩

/-- A suffix of the word starting with `bit 0` starts a cell. -/
theorem suffix_wordOf_bit0 {b : Bool} {s : List (Sym S.C)} (hs : .bit 0 b :: s <:+ S.wordOf B) :
    ∃ t i c, S.cellAt B t i = some c ∧ i.testBit 0 = b ∧
      Sym.bit 0 b :: s = S.bitsOf i ++ .cell c :: S.tailFrom B t (i + 1) := by
  obtain ⟨t, i, c, hc, -, hb, h⟩ := S.suffix_wordOf_bit hs
  exact ⟨t, i, c, hc, hb, by simpa using h⟩

theorem infix_iff_append_suffix {α : Type} {f w : List α} :
    f <:+: w ↔ ∃ r, f ++ r <:+ w := by
  rw [List.infix_iff_prefix_suffix]
  constructor
  · rintro ⟨t, ⟨r, rfl⟩, h⟩; exact ⟨r, h⟩
  · rintro ⟨r, h⟩; exact ⟨f ++ r, List.prefix_append _ _, h⟩

theorem pmatch_two_iff {α : Type} {A A' : List α} {f : List α} :
    PMatch [(A, []), (A', [])] f ↔ ∃ x ∈ A, ∃ y ∈ A', f = [x, y] := by
  simp only [pmatch_cons_iff, gap_nil_iff, pmatch_nil_iff]
  constructor
  · rintro ⟨x, u, v, rfl, hx, rfl, y, u', v', rfl, hy, rfl, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, [], [y], rfl, hx, rfl, y, [], [], rfl, hy, rfl, rfl⟩

/-! ### Local errors -/

theorem Shape.not_f1 (hB : Shape S B) {f r : List (Sym S.C)} (hs : f ++ r <:+ S.wordOf B) :
    ∀ pat ∈ S.f1Pats, ¬ PMatch pat f := by
  intro pat hpat hf
  simp only [f1Pats, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range] at hpat
  rcases hpat with (rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩
  · -- start, then a bit 0
    obtain ⟨x, hx, y, hy, rfl⟩ := pmatch_two_iff.1 hf
    simp only [List.mem_singleton] at hx; subst hx
    rw [S.mem_notIn, S.mem_bitPair] at hy
    have := S.suffix_wordOf_start hs
    obtain ⟨c, -, he⟩ := hB.tail_zero (List.length_pos_iff.2 hB.ne_nil)
    rw [he, hB.bitsOf_eq] at this
    simp only [List.cons_append, List.nil_append, List.append_eq, List.cons.injEq] at this
    exact hy.2 ⟨_, this.1⟩
  · -- the last bit, then a cell
    obtain ⟨x, hx, y, hy, rfl⟩ := pmatch_two_iff.1 hf
    obtain ⟨b, rfl⟩ := S.mem_bitPair.1 hx
    rw [S.mem_notIn, S.mem_cellsL] at hy
    obtain ⟨t, i, c, hc, -, -, h⟩ := S.suffix_wordOf_bit hs
    rw [S.bitsOf_drop (by have := hB.one_le_m; omega),
      show S.m - 1 + 1 = S.m by have := hB.one_le_m; omega, S.bitsOf_drop_m] at h
    simp only [List.cons_append, List.nil_append, List.append_eq, List.cons.injEq] at h
    exact hy.2 ⟨c, (hB.cellAt_lt hc).2.2, h.2.1⟩
  · -- a cell, then a bit 0, a separator or the end
    obtain ⟨x, hx, y, hy, rfl⟩ := pmatch_two_iff.1 hf
    obtain ⟨c, -, rfl⟩ := S.mem_cellsL.1 hx
    rw [S.mem_notIn] at hy
    obtain ⟨t, i, hc, h⟩ := S.suffix_wordOf_cell hs
    rcases hB.after_cell hc h.symm with ⟨b, -, rfl, -⟩ | ⟨rfl | rfl, -⟩ <;> simp [bitPair] at hy
  · -- a separator, then a bit 0
    obtain ⟨x, hx, y, hy, rfl⟩ := pmatch_two_iff.1 hf
    simp only [List.mem_singleton] at hx; subst hx
    rw [S.mem_notIn, S.mem_bitPair] at hy
    obtain ⟨t, -, ht, h⟩ := S.suffix_wordOf_sep hs
    obtain ⟨c, -, he⟩ := hB.tail_zero ht
    rw [he, hB.bitsOf_eq] at h
    simp only [List.cons_append, List.nil_append, List.append_eq, List.cons.injEq] at h
    exact hy.2 ⟨_, h.1⟩
  · -- bit `j`, then bit `j + 1`
    obtain ⟨x, hx, y, hy, rfl⟩ := pmatch_two_iff.1 hf
    obtain ⟨b, rfl⟩ := S.mem_bitPair.1 hx
    rw [S.mem_notIn, S.mem_bitPair] at hy
    obtain ⟨t, i, c, hc, -, -, h⟩ := S.suffix_wordOf_bit hs
    rw [S.bitsOf_drop (by omega), S.bitsOf_drop (by omega)] at h
    simp only [List.cons_append, List.nil_append, List.append_eq, List.cons.injEq] at h
    exact hy.2 ⟨_, h.2.1⟩

theorem Shape.not_f2 (hB : Shape S B) {f r : List (Sym S.C)} (hs : f ++ r <:+ S.wordOf B) :
    ¬ PMatch S.f2Pat f := by
  intro hf
  simp only [f2Pat, pmatch_cons_iff, gap_nil_iff, pmatch_nil_iff] at hf
  obtain ⟨x, u, v, rfl, hx, hu, z, u', v', rfl, hz, rfl, rfl⟩ := hf
  obtain ⟨j, hj, rfl⟩ := S.mem_onesL.1 hz
  have key : ∀ t, t < B.length → u ++ Sym.bit j true :: r = S.tailFrom B t 0 → False := by
    intro t ht h
    obtain ⟨c, -, he⟩ := hB.tail_zero ht
    rw [he] at h
    have := (S.bits_prefix (A := S.bitsOf 0) (V := u) (x0 := .cell c) (z := .bit j true)
      (R := S.tailFrom B t 1) (R' := r) (fun x hx => S.isBit_of_mem_bitsOf hx)
      (fun x hx => S.isBit_of_mem_bitsL (hu x hx)) (by simp) h.symm).1 trivial
    have := (S.bit_mem_bitsOf this).2
    simp at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact key 0 (List.length_pos_iff.2 hB.ne_nil) (S.suffix_wordOf_start (by simpa using hs))
  · obtain ⟨t, -, ht, h⟩ := S.suffix_wordOf_sep (by simpa using hs)
    exact key t ht h

theorem Shape.not_f3 (hB : Shape S B) {f r : List (Sym S.C)} (hs : f ++ r <:+ S.wordOf B) :
    ¬ PMatch S.f3Pat f := by
  intro hf
  simp only [f3Pat, pmatch_cons_iff, gap_nil_iff, pmatch_nil_iff] at hf
  obtain ⟨x, u, v, rfl, hx, hu, z, u', v', rfl, hz, rfl, y, u'', v'', rfl, hy, rfl, rfl⟩ := hf
  obtain ⟨j, hj, rfl⟩ := S.mem_zerosL.1 hx
  obtain ⟨c, -, rfl⟩ := S.mem_cellsL.1 hz
  obtain ⟨t, i, c', hc', -, hbit, h⟩ := S.suffix_wordOf_bit (s := u ++ (.cell c :: y :: r))
    (by simpa using hs)
  have h2 := (S.bits_prefix (A := (S.bitsOf i).drop j) (V := Sym.bit j false :: u)
    (x0 := .cell c') (z := .cell c) (R := S.tailFrom B t (i + 1)) (R' := y :: r)
    (fun x hx => S.isBit_of_mem_bitsOf (List.mem_of_mem_drop hx))
    (by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · trivial
      · exact S.isBit_of_mem_bitsL (hu x hx)) (by simp) (by simpa using h.symm)).2 (by simp)
  obtain ⟨-, hcc, he⟩ := h2
  cases hcc
  rcases hB.after_cell hc' he.symm with ⟨b, c'', h1, -⟩ | ⟨-, hi⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> simp at h1
  · have : i = 2 ^ S.m - 1 := by omega
    subst this
    rw [Nat.testBit_two_pow_sub_one] at hbit
    simp at hbit
    omega

end Sys

end Proof
