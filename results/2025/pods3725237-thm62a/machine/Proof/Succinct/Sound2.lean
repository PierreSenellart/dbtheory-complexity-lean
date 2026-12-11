import Proof.Succinct.Sound

/-!
# The words of valid tables have no error factor (continued)
-/

namespace Proof

namespace Sys

variable {S : Sys}

open Sym

variable {B : List (List S.C)}

theorem bits_cons_false {u r r' : List (Sym S.C)} {z y : Sym S.C} (hu : ∀ x ∈ u, IsBit x)
    (hz : IsBit z) (hy : ¬ IsBit y) (h : u ++ z :: r = y :: r') : False := by
  have := (S.bits_prefix (A := []) (V := u) (x0 := y) (z := z) (R := r') (R' := r)
    (by simp) hu hy (by simpa using h.symm)).1 hz
  simp at this

/-- After a cell, a run of bits ending with `bit i x` is in the address of the next cell. -/
theorem Shape.next_bit (hB : Shape S B) {t a : ℕ} {c : S.C} (hc : S.cellAt B t a = some c)
    {u r : List (Sym S.C)} {i : ℕ} {x : Bool} (hu : ∀ y ∈ u, y ∈ S.bitsL)
    (h : u ++ Sym.bit i x :: r = S.tailFrom B t (a + 1)) : (a + 1).testBit i = x := by
  rcases hB.tail_cases hc with ⟨c', -, he⟩ | ⟨-, he | ⟨-, he⟩⟩
  · rw [he] at h
    have := (S.bits_prefix (A := S.bitsOf (a + 1)) (V := u) (x0 := .cell c') (z := .bit i x)
      (R := S.tailFrom B t (a + 2)) (R' := r) (fun y hy => S.isBit_of_mem_bitsOf hy)
      (fun y hy => S.isBit_of_mem_bitsL (hu y hy)) (by simp) h.symm).1 trivial
    exact (S.bit_mem_bitsOf this).2
  · exact (bits_cons_false (z := Sym.bit i x) (fun y hy => S.isBit_of_mem_bitsL (hu y hy))
      trivial (by simp) (h.trans he)).elim
  · exact (bits_cons_false (z := Sym.bit i x) (fun y hy => S.isBit_of_mem_bitsL (hu y hy))
      trivial (by simp) (h.trans he)).elim

theorem Shape.not_f4a (hB : Shape S B) {f r : List (Sym S.C)} (hs : f ++ r <:+ S.wordOf B)
    (i : ℕ) (x : Bool) : ¬ PMatch (S.f4aPat i x) f := by
  intro hf
  rw [f4aPat, pmatch_append_iff] at hf
  obtain ⟨f1, f2, rfl, h1, h2⟩ := hf
  rw [show (List.range i).map (fun j => (([.bit j true] : List (Sym S.C)), ([] : List (Sym S.C))))
    = ((List.range i).map fun j => (Sym.bit j true : Sym S.C)).map (fun y => ([y], [])) by
      simp [Function.comp_def], pmatch_singletons_iff] at h1
  subst h1
  simp only [pmatch_cons_iff, gap_nil_iff, pmatch_nil_iff, List.mem_singleton] at h2
  obtain ⟨_, u1, v1, rfl, rfl, hu1, z, u2, v2, rfl, hz, hu2, _, u3, v3, rfl, rfl, rfl, rfl⟩ := h2
  obtain ⟨c, -, rfl⟩ := S.mem_cellsL.1 hz
  set P := (List.range i).map (fun j => (Sym.bit j true : Sym S.C)) ++ Sym.bit i x :: u1 with hP
  have hPbits : ∀ y ∈ P, IsBit y := by
    intro y hy
    simp only [hP, List.mem_append, List.mem_map, List.mem_range, List.mem_cons] at hy
    rcases hy with ⟨j, -, rfl⟩ | rfl | hy
    · trivial
    · trivial
    · exact S.isBit_of_mem_bitsL (hu1 y hy)
  have hs' : P ++ Sym.cell c :: (u2 ++ Sym.bit i x :: r) <:+ S.wordOf B := by
    simpa [hP] using hs
  obtain ⟨b, P', hPe⟩ : ∃ b P', P = Sym.bit 0 b :: P' := by
    cases i with
    | zero => exact ⟨x, u1, by simp [hP]⟩
    | succ i =>
      refine ⟨true, (List.map (fun j => (Sym.bit j true : Sym S.C)) (List.map Nat.succ
        (List.range i))) ++ Sym.bit (i + 1) x :: u1, ?_⟩
      rw [hP, List.range_succ_eq_map]; simp
  rw [hPe] at hs'
  obtain ⟨t, a, c', hc', -, he0⟩ := suffix_wordOf_bit0 (by simpa using hs')
  have he : P ++ Sym.cell c :: (u2 ++ Sym.bit i x :: r) =
      S.bitsOf a ++ Sym.cell c' :: S.tailFrom B t (a + 1) := by
    rw [hPe]; simpa using he0
  obtain ⟨hPa, hcc, htail⟩ := (S.bits_prefix (A := S.bitsOf a) (V := P) (x0 := .cell c')
    (z := .cell c) (R := S.tailFrom B t (a + 1)) (R' := u2 ++ Sym.bit i x :: r)
    (fun y hy => S.isBit_of_mem_bitsOf hy) hPbits (by simp) (by simpa using he.symm)).2 (by simp)
  cases hcc
  have hall : ∀ j < i, a.testBit j = true := by
    intro j hj
    have : (Sym.bit j true : Sym S.C) ∈ S.bitsOf a := by
      rw [← hPa, hP]; simp [hj]
    exact (S.bit_mem_bitsOf this).2
  have hi : a.testBit i = x := by
    have : (Sym.bit i x : Sym S.C) ∈ S.bitsOf a := by rw [← hPa, hP]; simp
    exact (S.bit_mem_bitsOf this).2
  have hnext := hB.next_bit hc' hu2 htail
  rw [testBit_succ_of_all hall, hi] at hnext
  cases x <;> simp at hnext

theorem Shape.not_f4b (hB : Shape S B) {f r : List (Sym S.C)} (hs : f ++ r <:+ S.wordOf B)
    {j i : ℕ} (hji : j < i) (x : Bool) : ¬ PMatch (S.f4bPat j i x) f := by
  intro hf
  simp only [f4bPat, pmatch_cons_iff, gap_nil_iff, pmatch_nil_iff, List.mem_singleton] at hf
  obtain ⟨_, u1, v1, rfl, rfl, hu1, _, u2, v2, rfl, rfl, hu2, z, u3, v3, rfl, hz, hu3,
    _, u4, v4, rfl, rfl, rfl, rfl⟩ := hf
  obtain ⟨c, -, rfl⟩ := S.mem_cellsL.1 hz
  obtain ⟨t, a, c', hc', -, hja, he⟩ := S.suffix_wordOf_bit
    (s := u1 ++ Sym.bit i x :: u2 ++ Sym.cell c :: (u3 ++ Sym.bit i (!x) :: r)) (by simpa using hs)
  have hV : ∀ y ∈ Sym.bit j false :: (u1 ++ Sym.bit i x :: u2), IsBit y := by
    intro y hy
    simp only [List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | rfl | hy
    · trivial
    · exact S.isBit_of_mem_bitsL (hu1 y hy)
    · trivial
    · exact S.isBit_of_mem_bitsL (hu2 y hy)
  obtain ⟨hPa, hcc, htail⟩ := (S.bits_prefix (A := (S.bitsOf a).drop j)
    (V := Sym.bit j false :: (u1 ++ Sym.bit i x :: u2)) (x0 := .cell c')
    (z := .cell c) (R := S.tailFrom B t (a + 1)) (R' := u3 ++ Sym.bit i (!x) :: r)
    (fun y hy => S.isBit_of_mem_bitsOf (List.mem_of_mem_drop hy)) hV (by simp)
    (by simpa using he.symm)).2 (by simp)
  cases hcc
  have hi : a.testBit i = x := by
    have : (Sym.bit i x : Sym S.C) ∈ (S.bitsOf a).drop j := by rw [← hPa]; simp
    exact (S.bit_mem_bitsOf (List.mem_of_mem_drop this)).2
  have hnext := hB.next_bit hc' hu3 htail
  rw [testBit_succ_of_exists ⟨j, hji, hja⟩, hi] at hnext
  cases x <;> simp at hnext

theorem Shape.not_f4c (hB : Shape S B) {f r : List (Sym S.C)} (hs : f ++ r <:+ S.wordOf B) :
    ¬ PMatch S.f4cPat f := by
  intro hf
  rw [f4cPat, pmatch_append_iff] at hf
  obtain ⟨f1, f2, rfl, h1, h2⟩ := hf
  rw [show (List.range S.m).map (fun j => (([.bit j true] : List (Sym S.C)), ([] : List (Sym S.C))))
    = ((List.range S.m).map fun j => (Sym.bit j true : Sym S.C)).map (fun y => ([y], [])) by
      simp [Function.comp_def], pmatch_singletons_iff] at h1
  subst h1
  obtain ⟨z, hz, y, hy, rfl⟩ := pmatch_two_iff.1 h2
  obtain ⟨c, -, rfl⟩ := S.mem_cellsL.1 hz
  obtain ⟨b, rfl⟩ := S.mem_bitPair.1 hy
  set P := (List.range S.m).map (fun j => (Sym.bit j true : Sym S.C)) with hP
  have hPbits : ∀ y ∈ P, IsBit y := by
    intro y hy; simp only [hP, List.mem_map] at hy; obtain ⟨j, -, rfl⟩ := hy; trivial
  obtain ⟨m', hm'⟩ : ∃ m', S.m = m' + 1 := ⟨S.m - 1, by have := hB.one_le_m; omega⟩
  have hPe : P = Sym.bit 0 true :: (List.map (fun j => (Sym.bit j true : Sym S.C))
      (List.map Nat.succ (List.range m'))) := by
    rw [hP, hm', List.range_succ_eq_map]; simp
  have hs' : P ++ Sym.cell c :: Sym.bit 0 b :: r <:+ S.wordOf B := by simpa [hP] using hs
  rw [hPe] at hs'
  obtain ⟨t, a, c', hc', -, he0⟩ := suffix_wordOf_bit0 (by simpa using hs')
  have he : P ++ Sym.cell c :: Sym.bit 0 b :: r =
      S.bitsOf a ++ Sym.cell c' :: S.tailFrom B t (a + 1) := by
    rw [hPe]; simpa using he0
  obtain ⟨hPa, hcc, htail⟩ := (S.bits_prefix (A := S.bitsOf a) (V := P) (x0 := .cell c')
    (z := .cell c) (R := S.tailFrom B t (a + 1)) (R' := Sym.bit 0 b :: r)
    (fun y hy => S.isBit_of_mem_bitsOf hy) hPbits (by simp) he.symm).2 (by simp)
  have ha : a = 2 ^ S.m - 1 := by
    have hlt := (hB.cellAt_lt hc').2.1
    apply S.eq_of_testBit_eq_lt hlt (by have := Nat.two_pow_pos S.m; omega)
    intro j hj
    have : (Sym.bit j true : Sym S.C) ∈ S.bitsOf a := by rw [← hPa, hP]; simp [hj]
    rw [(S.bit_mem_bitsOf this).2, Nat.testBit_two_pow_sub_one]
    simp [hj]
  rcases hB.tail_cases hc' with ⟨c'', hc'', -⟩ | ⟨-, he' | ⟨-, he'⟩⟩
  · have := (hB.cellAt_lt hc'').2.1
    have := Nat.two_pow_pos S.m
    omega
  · rw [he'] at htail; simp at htail
  · rw [he'] at htail; simp at htail

theorem Shape.not_f4 (hB : Shape S B) {f r : List (Sym S.C)} (hs : f ++ r <:+ S.wordOf B) :
    ∀ pat ∈ S.f4Pats, ¬ PMatch pat f := by
  intro pat hpat
  simp only [f4Pats, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hpat
  rcases hpat with (⟨i, -, rfl | rfl⟩ | ⟨i, -, j, hj, rfl | rfl⟩) | rfl
  · exact hB.not_f4a hs i false
  · exact hB.not_f4a hs i true
  · exact hB.not_f4b hs hj false
  · exact hB.not_f4b hs hj true
  · exact hB.not_f4c hs

/-- The adjacency, first and last conditions of valid tables. -/
structure RowsOK (S : Sys) (B : List (List S.C)) : Prop where
  adj : ∀ t a x y, S.cellAt B t a = some x → S.cellAt B t (a + 1) = some y → S.adj x y = true
  first : ∀ t x, S.cellAt B t 0 = some x → S.first x = true
  last : ∀ t x, S.cellAt B t (2 ^ S.m - 1) = some x → S.last x = true

theorem Shape.not_f5 (hB : Shape S B) (hR : RowsOK S B) {f r : List (Sym S.C)}
    (hs : f ++ r <:+ S.wordOf B) (x : S.C) : ¬ PMatch (S.f5Pat x) f := by
  intro hf
  simp only [f5Pat, pmatch_cons_iff, gap_nil_iff, pmatch_nil_iff, List.mem_singleton,
    List.mem_map, List.mem_filter] at hf
  obtain ⟨_, u, v, rfl, rfl, hu, _, u', v', rfl, ⟨y, ⟨-, hy⟩, rfl⟩, rfl, rfl⟩ := hf
  obtain ⟨t, i, hc, he⟩ := S.suffix_wordOf_cell (s := u ++ Sym.cell y :: r) (by simpa using hs)
  rcases hB.tail_cases hc with ⟨c', hc', he'⟩ | ⟨-, he' | ⟨-, he'⟩⟩
  · rw [he'] at he
    obtain ⟨-, hcc, -⟩ := (S.bits_prefix (A := S.bitsOf (i + 1)) (V := u) (x0 := .cell c')
      (z := .cell y) (R := S.tailFrom B t (i + 2)) (R' := r)
      (fun y hy => S.isBit_of_mem_bitsOf hy) (fun y hy => S.isBit_of_mem_bitsL (hu y hy))
      (by simp) he.symm).2 (by simp)
    cases hcc
    have := hR.adj t i x y hc hc'
    simp [this] at hy
  · rw [he'] at he
    obtain ⟨-, hcc, -⟩ := (S.bits_prefix (A := []) (V := u) (x0 := .stop) (z := .cell y)
      (R := []) (R' := r) (by simp) (fun y hy => S.isBit_of_mem_bitsL (hu y hy))
      (by simp) (by simpa using he.symm)).2 (by simp)
    cases hcc
  · rw [he'] at he
    obtain ⟨-, hcc, -⟩ := (S.bits_prefix (A := []) (V := u) (x0 := .sep) (z := .cell y)
      (R := S.tailFrom B (t + 1) 0) (R' := r) (by simp)
      (fun y hy => S.isBit_of_mem_bitsL (hu y hy)) (by simp) (by simpa using he.symm)).2 (by simp)
    cases hcc

theorem Shape.not_f6 (hB : Shape S B) (hR : RowsOK S B) {f r : List (Sym S.C)}
    (hs : f ++ r <:+ S.wordOf B) : ∀ pat ∈ S.f6Pats, ¬ PMatch pat f := by
  intro pat hpat hf
  simp only [f6Pats, List.mem_cons, List.not_mem_nil, or_false] at hpat
  rcases hpat with rfl | rfl
  · simp only [pmatch_cons_iff, gap_nil_iff, pmatch_nil_iff, List.mem_map, List.mem_filter] at hf
    obtain ⟨z, u, v, rfl, hz, hu, _, u', v', rfl, ⟨y, ⟨-, hy⟩, rfl⟩, rfl, rfl⟩ := hf
    have key : ∀ t, t < B.length → u ++ Sym.cell y :: r = S.tailFrom B t 0 → False := by
      intro t ht h
      obtain ⟨c, hc, he⟩ := hB.tail_zero ht
      rw [he] at h
      obtain ⟨-, hcc, -⟩ := (S.bits_prefix (A := S.bitsOf 0) (V := u) (x0 := .cell c)
        (z := .cell y) (R := S.tailFrom B t 1) (R' := r)
        (fun y hy => S.isBit_of_mem_bitsOf hy) (fun y hy => S.isBit_of_mem_bitsL (hu y hy))
        (by simp) h.symm).2 (by simp)
      cases hcc
      have := hR.first t y hc
      simp [this] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact key 0 (List.length_pos_iff.2 hB.ne_nil) (S.suffix_wordOf_start (by simpa using hs))
    · obtain ⟨t, -, ht, h⟩ := S.suffix_wordOf_sep (s := u ++ Sym.cell y :: r) (by simpa using hs)
      exact key t ht h
  · obtain ⟨x, hx, z, hz, rfl⟩ := pmatch_two_iff.1 hf
    simp only [List.mem_map, List.mem_filter] at hx
    obtain ⟨y, ⟨-, hy⟩, rfl⟩ := hx
    obtain ⟨t, i, hc, he⟩ := S.suffix_wordOf_cell (s := z :: r) (by simpa using hs)
    rcases hB.after_cell hc he.symm with ⟨b, -, rfl, -⟩ | ⟨-, hi⟩
    · simp at hz
    · have : i = 2 ^ S.m - 1 := by omega
      subst this
      have := hR.last t y hc
      simp [this] at hy

/-- No factor of the word of a table of the right shape is a local error. -/
theorem Shape.not_F (hB : Shape S B) (hR : RowsOK S B) {f : List (Sym S.C)}
    (hf : f <:+: S.wordOf B) : ∀ pat ∈ S.Fpats, ¬ PMatch pat f := by
  obtain ⟨r, hs⟩ := infix_iff_append_suffix.1 hf
  intro pat hpat
  simp only [Fpats, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hpat
  rcases hpat with (((h | rfl | rfl) | h) | ⟨x, -, rfl⟩) | h
  · exact hB.not_f1 hs pat h
  · exact hB.not_f2 hs
  · exact hB.not_f3 hs
  · exact hB.not_f4 hs pat h
  · exact hB.not_f5 hR hs x
  · exact hB.not_f6 hR hs pat h

end Sys

end Proof
