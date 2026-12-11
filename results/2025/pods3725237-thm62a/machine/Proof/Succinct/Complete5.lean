import Proof.Succinct.Complete4

/-!
# Completeness: the conditions of valid tables
-/

namespace Proof

namespace Sys

variable {S : Sys}

open Sym

variable {B : List (List S.C)}

theorem tailFrom_split {t a : ℕ} (ha : a ≤ (B.getD t []).length) :
    S.tailFrom B t 0 = S.blockFrom ((B.getD t []).take a) 0 ++ S.tailFrom B t a := by
  unfold tailFrom
  conv_lhs => rw [List.drop_zero, ← List.take_append_drop a (B.getD t [])]
  rw [blockFrom_append, List.length_take, Nat.min_eq_left ha, List.append_assoc]
  simp

theorem Shape.blockFrom_prefix (hB : Shape S B) {t : ℕ} (ht : t < B.length) :
    ∀ (D : List S.C) (a : ℕ) (Z : List (Sym S.C)), S.blockFrom D a ++ Z = S.tailFrom B t a →
      (∀ k (hk : k < D.length), S.cellAt B t (a + k) = some D[k]) ∧
        Z = S.tailFrom B t (a + D.length) := by
  intro D
  induction D with
  | nil => intro a Z h; simpa [blockFrom] using h
  | cons d D ih =>
    intro a Z h
    by_cases ha : a < 2 ^ S.m
    · obtain ⟨c, hc⟩ := hB.cellAt_exists ht ha
      rw [S.tailFrom_of_lt hc] at h
      simp only [blockFrom, List.append_assoc, List.cons_append] at h
      have h' := List.append_cancel_left h
      simp only [List.cons.injEq, Sym.cell.injEq] at h'
      obtain ⟨rfl, h''⟩ := h'
      obtain ⟨h1, h2⟩ := ih (a + 1) Z h''
      refine ⟨?_, by rw [h2]; simp [Nat.add_assoc, Nat.add_comm 1]⟩
      intro k hk
      cases k with
      | zero => simpa using hc
      | succ k =>
        have := h1 k (by simpa using hk)
        simpa [Nat.add_assoc, Nat.add_comm 1] using this
    · exfalso
      have hl := hB.length_eq _ (List.getElem_mem ht)
      rw [S.tailFrom_of_ge (by rw [S.getD_eq_getElem' ht, hl]; omega)] at h
      rw [blockFrom, hB.bitsOf_eq] at h
      by_cases ht' : t + 1 < B.length
      · rw [S.after_drop_of_lt ht'] at h; simp at h
      · rw [S.after_drop_of_ge (by omega)] at h; simp at h

theorem first_sep_eq {P Q P' Q' : List (Sym S.C)} (h : P ++ .sep :: Q = P' ++ .sep :: Q')
    (hP : .sep ∉ P) (hP' : .sep ∉ P') : P = P' ∧ Q = Q' := by
  obtain ⟨Y0, hY, hPe⟩ := first_sep h hP hP'
  rcases Y0 with _ | ⟨y, Y0⟩
  · simp only [List.nil_append, List.cons.injEq, true_and] at hY
    simp only [List.append_nil] at hPe
    exact ⟨hPe, hY.symm⟩
  · simp only [List.cons_append, List.cons.injEq] at hY
    obtain ⟨rfl, -⟩ := hY
    exact absurd (by rw [hPe]; simp) hP

theorem cell_mem_blockFrom {cs : List S.C} {c : S.C} (h : c ∈ cs) (a : ℕ) :
    Sym.cell c ∈ S.blockFrom cs a := by
  induction cs generalizing a with
  | nil => simp at h
  | cons d cs ih =>
    simp only [List.mem_cons] at h
    simp only [blockFrom, List.mem_append, List.mem_cons]
    rcases h with rfl | h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (ih h _))

theorem c0_of_mem_c0bitsL {c : S.C} (h : Sym.cell c ∈ S.c0bitsL) : S.c0 c = true := by
  simp only [c0bitsL, List.mem_append, List.mem_map, List.mem_filter] at h
  rcases h with h | ⟨d, ⟨-, hd⟩, he⟩
  · exact absurd (S.isBit_of_mem_bitsL h) (by simp)
  · cases he; exact hd

theorem gPat_mem_Lpats {j : ℕ} {x : S.C} (hx : x ∈ S.cells) (b : Bool) :
    S.gPat j x b ∈ S.Lpats j := by
  simp only [Lpats, Gpats, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false]
  left; right
  exact ⟨x, hx, by cases b <;> simp⟩

/-- The vertical error at address `a`, as a factor of the word. -/
theorem Shape.vertical_factor (hB : Shape S B) {t a : ℕ} {x y : S.C}
    (hx : S.cellAt B t a = some x) (hy : S.cellAt B (t + 1) a = some y) :
    S.bitsOf a ++ .cell x :: (S.blockFrom ((B.getD t []).drop (a + 1)) (a + 1) ++ .sep ::
      (S.blockFrom ((B.getD (t + 1) []).take a) 0 ++ (S.bitsOf a ++ [.cell y]))) <:+:
      S.wordOf B := by
  have ht1 := (hB.cellAt_lt hy).1
  have ha := (hB.cellAt_lt hy).2.1
  have hl := hB.length_eq _ (List.getElem_mem ht1)
  have e : S.tailFrom B t a = (S.bitsOf a ++ .cell x :: (S.blockFrom ((B.getD t []).drop (a + 1))
      (a + 1) ++ .sep :: (S.blockFrom ((B.getD (t + 1) []).take a) 0 ++ (S.bitsOf a ++
      [.cell y])))) ++ S.tailFrom B (t + 1) (a + 1) := by
    rw [S.tailFrom_of_lt hx]
    conv_lhs => rw [tailFrom, S.after_drop_of_lt ht1,
      S.tailFrom_split (B := B) (t := t + 1) (a := a) (by rw [S.getD_eq_getElem' ht1, hl]; omega),
      S.tailFrom_of_lt hy]
    simp
  exact (List.IsPrefix.isInfix ⟨_, e.symm⟩).trans (S.tailFrom_suffix_wordOf B t a).isInfix

theorem Shape.vertical_match (hB : Shape S B) {t a : ℕ} {x y : S.C}
    (hx : S.cellAt B t a = some x) (hy : S.cellAt B (t + 1) a = some y) (hbad : S.bad x y = true)
    {j : ℕ} (hj : j < S.m) :
    PMatch (S.gPat j x (a.testBit j)) (S.bitsOf a ++ .cell x ::
      (S.blockFrom ((B.getD t []).drop (a + 1)) (a + 1) ++ .sep ::
      (S.blockFrom ((B.getD (t + 1) []).take a) 0 ++ (S.bitsOf a ++ [.cell y])))) := by
  have hxc := (hB.cellAt_lt hx).2.2
  have hyc := (hB.cellAt_lt hy).2.2
  have ht := (hB.cellAt_lt hx).1
  have ht1 := (hB.cellAt_lt hy).1
  have hG1 : ∀ z ∈ S.blockFrom ((B.getD t []).drop (a + 1)) (a + 1), z ∈ S.nonSep :=
    fun z hz => S.nonSep_of_blockFrom (fun c hc => hB.mem_cells _ (List.getElem_mem ht) c
      (by rw [S.getD_eq_getElem' ht] at hc; exact List.mem_of_mem_drop hc)) hz
  have hG2 : ∀ z ∈ S.blockFrom ((B.getD (t + 1) []).take a) 0, z ∈ S.nonSep :=
    fun z hz => S.nonSep_of_blockFrom (fun c hc => hB.mem_cells _ (List.getElem_mem ht1) c
      (by rw [S.getD_eq_getElem' ht1] at hc; exact List.mem_of_mem_take hc)) hz
  have hbits_nonSep : ∀ z ∈ S.bitsOf a, z ∈ S.nonSep := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := S.mem_bitsOf.1 hz
    exact S.mem_nonSep.2 ⟨S.mem_alph.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, _, rfl⟩)))),
      by simp⟩
  have hyb : Sym.cell y ∈ S.badL x := by
    simp only [badL, List.mem_map, List.mem_filter]; exact ⟨y, ⟨hyc, hbad⟩, rfl⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [gPat, if_pos rfl]
    have hsplit := hB.bitsOf_eq a
    have hm := PMatch.cons (S := [Sym.bit 0 (a.testBit 0)]) (T := S.bitsL) (a := .bit 0 (a.testBit 0))
      (u := (S.bitsOf a).drop 1) (List.mem_singleton_self _)
      (S.mem_bitsL_of_mem_drop_bitsOf (List.prefix_refl _))
      (PMatch.cons (S := [Sym.cell x]) (T := S.nonSep) (u := S.blockFrom ((B.getD t []).drop (a + 1)) (a + 1))
        (List.mem_singleton_self _) hG1
        (PMatch.cons (S := [Sym.sep]) (T := S.nonSep) (u := S.blockFrom ((B.getD (t + 1) []).take a) 0)
          (List.mem_singleton_self _) hG2
          (PMatch.cons (S := [Sym.bit 0 (a.testBit 0)]) (T := S.bitsL) (u := (S.bitsOf a).drop 1)
            (List.mem_singleton_self _) (S.mem_bitsL_of_mem_drop_bitsOf (List.prefix_refl _))
            (PMatch.cons (S := S.badL x) (T := []) (u := []) (v := []) hyb (by simp) .nil))))
    convert hm using 1
    conv_lhs => rw [hsplit]
    simp
  · rw [gPat, if_neg (by omega)]
    have hsplit : S.bitsOf a = .bit 0 (a.testBit 0) :: (((S.bitsOf a).drop 1).take (j - 0 - 1) ++
        .bit j (a.testBit j) :: (S.bitsOf a).drop (j + 1)) := by
      rw [← S.bitsOf_drop_split a (j := 0) (i := j) hj0 hj]; simp
    have hP1 : ∀ z ∈ ((S.bitsOf a).drop 1).take (j - 0 - 1), z ∈ S.bitsL :=
      S.mem_bitsL_of_mem_drop_bitsOf (List.take_prefix _ _)
    have hP2 : ∀ z ∈ (S.bitsOf a).drop (j + 1), z ∈ S.bitsL :=
      S.mem_bitsL_of_mem_drop_bitsOf (List.prefix_refl _)
    have hgap : ∀ z ∈ S.blockFrom ((B.getD (t + 1) []).take a) 0 ++ .bit 0 (a.testBit 0) ::
        ((S.bitsOf a).drop 1).take (j - 0 - 1), z ∈ S.nonSep := by
      intro z hz
      simp only [List.mem_append, List.mem_cons] at hz
      rcases hz with hz | rfl | hz
      · exact hG2 z hz
      · exact hbits_nonSep _ (by rw [hsplit]; simp)
      · exact hbits_nonSep _ (List.mem_of_mem_drop (List.mem_of_mem_take hz))
    have hm := PMatch.cons (S := S.bitPair 0) (T := S.bitsL) (a := .bit 0 (a.testBit 0))
      (u := ((S.bitsOf a).drop 1).take (j - 0 - 1)) (S.mem_bitPair.2 ⟨_, rfl⟩) hP1
      (PMatch.cons (S := [Sym.bit j (a.testBit j)]) (T := S.bitsL) (u := (S.bitsOf a).drop (j + 1))
        (List.mem_singleton_self _) hP2
        (PMatch.cons (S := [Sym.cell x]) (T := S.nonSep)
          (u := S.blockFrom ((B.getD t []).drop (a + 1)) (a + 1)) (List.mem_singleton_self _) hG1
          (PMatch.cons (S := [Sym.sep]) (T := S.nonSep)
            (u := S.blockFrom ((B.getD (t + 1) []).take a) 0 ++ .bit 0 (a.testBit 0) ::
              ((S.bitsOf a).drop 1).take (j - 0 - 1)) (List.mem_singleton_self _) hgap
            (PMatch.cons (S := [Sym.bit j (a.testBit j)]) (T := S.bitsL)
              (u := (S.bitsOf a).drop (j + 1)) (List.mem_singleton_self _) hP2
              (PMatch.cons (S := S.badL x) (T := []) (u := []) (v := []) hyb (by simp) .nil)))))
    convert hm using 1
    conv_lhs => rw [hsplit]
    simp

end Sys

end Proof
