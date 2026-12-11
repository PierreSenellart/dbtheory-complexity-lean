import Proof.Succinct.Sound2

/-!
# Vertical errors in the words of tables
-/

namespace Proof

namespace Sys

variable {S : Sys}

open Sym

variable {B : List (List S.C)}

theorem length_blockFrom (cs : List S.C) (a : ℕ) :
    (S.blockFrom cs a).length = cs.length * (S.m + 1) := by
  induction cs generalizing a with
  | nil => simp [blockFrom]
  | cons c cs ih => simp [blockFrom, ih]; ring

theorem count_sep_tailFrom {t : ℕ} (a : ℕ) (ht : t < B.length) :
    (S.tailFrom B t a).count .sep = B.length - (t + 1) := by
  simp [tailFrom, List.count_append, count_sep_blockFrom, count_sep_after]

theorem Shape.tailFrom_inj (hB : Shape S B) {t1 t2 i1 i2 : ℕ} {c1 c2 : S.C}
    (h1 : S.cellAt B t1 i1 = some c1) (h2 : S.cellAt B t2 i2 = some c2)
    (h : S.tailFrom B t1 (i1 + 1) = S.tailFrom B t2 (i2 + 1)) : t1 = t2 ∧ i1 = i2 := by
  obtain ⟨ht1, hi1, -⟩ := hB.cellAt_lt h1
  obtain ⟨ht2, hi2, -⟩ := hB.cellAt_lt h2
  have hc := congrArg (List.count .sep) h
  rw [count_sep_tailFrom _ ht1, count_sep_tailFrom _ ht2] at hc
  have ht : t1 = t2 := by omega
  subst ht
  refine ⟨rfl, ?_⟩
  have hl := congrArg List.length h
  have hrow := hB.length_eq _ (List.getElem_mem ht1)
  simp only [tailFrom, List.length_append, length_blockFrom, List.length_drop,
    S.getD_eq_getElem' ht1, hrow] at hl
  have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos S.m) (Nat.add_right_cancel hl)
  omega

theorem first_sep {u v X Y : List (Sym S.C)} (h : u ++ .sep :: v = X ++ Y) (hu : .sep ∉ u)
    (hX : .sep ∉ X) : ∃ Y0, Y = Y0 ++ .sep :: v ∧ u = X ++ Y0 := by
  rcases List.append_eq_append_iff.1 h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · rcases as with _ | ⟨a, as⟩
    · simp only [List.append_nil] at h1
      subst h1
      exact ⟨[], by simpa using h2.symm, by simp⟩
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      exact absurd (by rw [h1]; simp) hX
  · exact ⟨bs, h2, h1⟩

/-- A factor in every `Gⱼ` reveals a vertical error. -/
theorem Shape.G_bad (hB : Shape S B) {f r : List (Sym S.C)} (hs : f ++ r <:+ S.wordOf B)
    (hG : ∀ j < S.m, ∃ x b, PMatch (S.gPat j x b) f) :
    ∃ t a x y, S.cellAt B t a = some x ∧ S.cellAt B (t + 1) a = some y ∧ S.bad x y = true := by
  have hm := hB.one_le_m
  obtain ⟨x, b, h0⟩ := hG 0 (by omega)
  simp only [gPat, ite_true, pmatch_cons_iff, gap_nil_iff, pmatch_nil_iff, List.mem_singleton,
    badL, List.mem_map, List.mem_filter] at h0
  obtain ⟨_, u1, v1, rfl, rfl, hu1, _, u2, v2, rfl, rfl, hu2, _, u3, v3, rfl, rfl, hu3,
    _, u4, v4, rfl, rfl, hu4, _, u5, v5, rfl, ⟨y, ⟨-, hy⟩, rfl⟩, rfl, rfl⟩ := h0
  have hsep : ∀ l : List (Sym S.C), (∀ z ∈ l, z ∈ S.nonSep) → .sep ∉ l := by
    intro l hl hsl
    exact ((S.mem_nonSep).1 (hl _ hsl)).2 rfl
  -- the first cell
  obtain ⟨t, a, c, hc, hb, he⟩ := suffix_wordOf_bit0
    (s := u1 ++ Sym.cell x :: (u2 ++ Sym.sep :: (u3 ++ Sym.bit 0 b :: (u4 ++ Sym.cell y :: r))))
    (by simpa using hs)
  have hV1 : ∀ z ∈ Sym.bit 0 b :: u1, IsBit z := by
    intro z hz; simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · trivial
    · exact S.isBit_of_mem_bitsL (hu1 z hz)
  obtain ⟨hA, hxc, htail⟩ := (S.bits_prefix (A := S.bitsOf a) (V := Sym.bit 0 b :: u1)
    (x0 := .cell c) (z := .cell x) (R := S.tailFrom B t (a + 1))
    (R' := u2 ++ Sym.sep :: (u3 ++ Sym.bit 0 b :: (u4 ++ Sym.cell y :: r)))
    (fun z hz => S.isBit_of_mem_bitsOf hz) hV1 (by simp) (by simpa using he.symm)).2 (by simp)
  cases hxc
  -- the separator
  have ht1 : t + 1 < B.length ∧ u3 ++ Sym.bit 0 b :: (u4 ++ Sym.cell y :: r) =
      S.tailFrom B (t + 1) 0 := by
    unfold tailFrom at htail
    obtain ⟨Y0, hY, hu2e⟩ := first_sep htail (hsep u2 hu2) S.sep_notMem_blockFrom
    by_cases ht : t + 1 < B.length
    · rw [S.after_drop_of_lt ht] at hY
      rcases Y0 with _ | ⟨z, Y0⟩
      · simp only [List.nil_append, List.cons.injEq, true_and] at hY
        exact ⟨ht, hY.symm⟩
      · simp only [List.cons_append, List.cons.injEq] at hY
        obtain ⟨rfl, -⟩ := hY
        exact absurd (hu2e ▸ List.mem_append_right _ (List.mem_cons_self ..)) (hsep u2 hu2)
    · rw [S.after_drop_of_ge (by omega)] at hY
      exfalso
      have : Sym.sep ∈ Y0 ++ Sym.sep :: (u3 ++ Sym.bit 0 b :: (u4 ++ Sym.cell y :: r)) := by simp
      rw [← hY] at this
      simp at this
  obtain ⟨ht1, htail2⟩ := ht1
  -- the second cell
  have hsuf2 : Sym.bit 0 b :: (u4 ++ Sym.cell y :: r) <:+ S.wordOf B := by
    have : Sym.bit 0 b :: (u4 ++ Sym.cell y :: r) <:+ S.tailFrom B (t + 1) 0 :=
      htail2 ▸ List.suffix_append _ _
    exact this.trans (S.tailFrom_suffix_wordOf B (t + 1) 0)
  obtain ⟨t', a', c', hc', hb', he'⟩ := suffix_wordOf_bit0 hsuf2
  have hV4 : ∀ z ∈ Sym.bit 0 b :: u4, IsBit z := by
    intro z hz; simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · trivial
    · exact S.isBit_of_mem_bitsL (hu4 z hz)
  obtain ⟨hA', hyc, hr⟩ := (S.bits_prefix (A := S.bitsOf a') (V := Sym.bit 0 b :: u4)
    (x0 := .cell c') (z := .cell y) (R := S.tailFrom B t' (a' + 1)) (R' := r)
    (fun z hz => S.isBit_of_mem_bitsOf hz) hV4 (by simp) (by simpa using he'.symm)).2 (by simp)
  cases hyc
  have htt : t' = t + 1 := by
    have e : S.tailFrom B (t + 1) 0 = u3 ++ S.tailFrom B t' a' := by
      rw [← htail2, S.tailFrom_of_lt hc', ← hA', hr]; simp
    have hc1 := congrArg (List.count .sep) e
    have ht' := (hB.cellAt_lt hc').1
    rw [List.count_append, count_sep_tailFrom _ ht1, count_sep_tailFrom _ ht',
      List.count_eq_zero.2 (hsep u3 hu3)] at hc1
    omega
  subst htt
  have hbit : ∀ j < S.m, a.testBit j = a'.testBit j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have h1 : (Sym.bit 0 b : Sym S.C) ∈ S.bitsOf a := by rw [← hA]; simp
      have h2 : (Sym.bit 0 b : Sym S.C) ∈ S.bitsOf a' := by rw [← hA']; simp
      rw [(S.bit_mem_bitsOf h1).2, (S.bit_mem_bitsOf h2).2]
    · obtain ⟨xj, bj, hgj⟩ := hG j hj
      simp only [gPat, if_neg (Nat.pos_iff_ne_zero.mp hj0), pmatch_cons_iff, gap_nil_iff,
        pmatch_nil_iff, List.mem_singleton, badL, List.mem_map, List.mem_filter] at hgj
      obtain ⟨z0, w1, x1, hfe, hz0, hw1, _, w2, x2, rfl, rfl, hw2, _, w3, x3, rfl, rfl, hw3,
        _, w4, x4, rfl, rfl, hw4, _, w5, x5, rfl, rfl, hw5, _, w6, x6, rfl, ⟨yj, ⟨-, -⟩, rfl⟩,
        rfl, rfl⟩ := hgj
      -- the front: bit `j` of the first address
      have hVj : ∀ z ∈ z0 :: (w1 ++ Sym.bit j bj :: w2), IsBit z := by
        intro z hz
        simp only [List.mem_cons, List.mem_append] at hz
        rcases hz with rfl | hz | rfl | hz
        · obtain ⟨_, rfl⟩ := S.mem_bitPair.1 hz0; trivial
        · exact S.isBit_of_mem_bitsL (hw1 z hz)
        · trivial
        · exact S.isBit_of_mem_bitsL (hw2 z hz)
      have hfront := (S.bits_prefix (A := S.bitsOf a) (V := z0 :: (w1 ++ Sym.bit j bj :: w2))
        (x0 := .cell x) (z := .cell xj)
        (R := u2 ++ Sym.sep :: (u3 ++ Sym.bit 0 b :: (u4 ++ [Sym.cell y])))
        (R' := w3 ++ Sym.sep :: (w4 ++ Sym.bit j bj :: (w5 ++ [Sym.cell yj])))
        (fun z hz => S.isBit_of_mem_bitsOf hz) hVj (by simp)
        (by rw [← hA]; simpa using hfe)).2 (by simp)
      have hja : a.testBit j = bj := by
        have : (Sym.bit j bj : Sym S.C) ∈ S.bitsOf a := by rw [← hfront.1]; simp
        exact (S.bit_mem_bitsOf this).2
      -- the back: bit `j` of the second address
      have hsufj : Sym.bit j bj :: (w5 ++ Sym.cell yj :: r) <:+ S.wordOf B := by
        have e : Sym.bit 0 b :: (u1 ++ Sym.cell x :: (u2 ++ Sym.sep :: (u3 ++ Sym.bit 0 b ::
            (u4 ++ [Sym.cell y])))) = (z0 :: (w1 ++ Sym.bit j bj :: (w2 ++ Sym.cell xj ::
            (w3 ++ Sym.sep :: w4)))) ++ (Sym.bit j bj :: (w5 ++ [Sym.cell yj])) := by
          simpa using hfe
        have hs' : (Sym.bit 0 b :: (u1 ++ Sym.cell x :: (u2 ++ Sym.sep :: (u3 ++ Sym.bit 0 b ::
            (u4 ++ [Sym.cell y]))))) ++ r <:+ S.wordOf B := by simpa using hs
        rw [e, List.append_assoc] at hs'
        refine (List.suffix_append (z0 :: (w1 ++ Sym.bit j bj :: (w2 ++ Sym.cell xj ::
            (w3 ++ Sym.sep :: w4)))) _).trans ?_
        simpa using hs'
      obtain ⟨t'', a'', c'', hc'', -, hja'', he''⟩ := S.suffix_wordOf_bit hsufj
      have hV5 : ∀ z ∈ Sym.bit j bj :: w5, IsBit z := by
        intro z hz; simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · trivial
        · exact S.isBit_of_mem_bitsL (hw5 z hz)
      obtain ⟨-, -, hr''⟩ := (S.bits_prefix (A := (S.bitsOf a'').drop j) (V := Sym.bit j bj :: w5)
        (x0 := .cell c'') (z := .cell yj) (R := S.tailFrom B t'' (a'' + 1)) (R' := r)
        (fun z hz => S.isBit_of_mem_bitsOf (List.mem_of_mem_drop hz)) hV5 (by simp)
        (by simpa using he''.symm)).2 (by simp)
      obtain ⟨-, rfl⟩ := hB.tailFrom_inj hc'' hc' (hr''.symm.trans hr)
      rw [hja, hja'']
  have haa := S.eq_of_testBit_eq_lt (hB.cellAt_lt hc).2.1 (hB.cellAt_lt hc').2.1 hbit
  subst haa
  exact ⟨t, a, x, y, hc, hc', hy⟩

end Sys

end Proof
