import Proof.Rows

/-! The original order of the test rows for `r_Sum` and `r_Lex`. -/

namespace Thm16

open Problem

section

variable (A : List (List Bool))

/-- The row `i` of the query matrix as a 0/1 function. -/
def rowF (i : ℕ) : Fin (WW A.length) → Bool := fun c => entry A i c

/-- The position of a test row in the original order for `r_Sum` and `r_Lex`: the `Y` rows
first, then the clause rows. -/
def keySL (i : ℕ) : ℕ := if i < 4 * A.length then pp A.length + i / 2 else (i - 4 * A.length - 1) / 2

theorem card_rowF_C {a : ℕ} (ha : a < 2 * A.length) :
    (Finset.univ.filter fun c => rowF A (2 * a) c = true).card = kk A.length * (A.length + 1) := by
  change (Finset.univ.filter fun c : Fin (WW A.length) => entry A (2 * a) c = true).card = _
  rw [card_fin_filter (P := fun c => entry A (2 * a) c = true)]
  have : (Finset.range (WW A.length)).filter (fun c => entry A (2 * a) c = true) =
      (Finset.range (nb A.length * kk A.length)).filter (fun c => inC A a (c / kk A.length) = true) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_range, entry_C A ha, Bool.and_eq_true,
      decide_eq_true_eq, mm_eq]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨of_decide_eq_true h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by unfold WW; rw [mm_eq]; omega, decide_eq_true h1, h2⟩
  rw [this, card_cols (fun b => inC A a b = true) (kk A.length) (by unfold kk; omega) (nb A.length),
    card_blocks A ha]

theorem card_rowF_Y {t : ℕ} (ht : t < pp A.length) :
    (Finset.univ.filter fun c => rowF A (4 * A.length + 1 + 2 * t) c = true).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨⟨mm A.length + pp A.length - 1 - t, by unfold WW; omega⟩, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, rowF,
    entry_Y A ht, beq_iff_eq]
  constructor
  · intro h; exact Fin.ext h
  · intro h; rw [h]

theorem lexLt_C_C {a b : ℕ} (ha : a < 2 * A.length) (hb : b < 2 * A.length) (hab : a < b) :
    lexLt (brow (rowF A (2 * a))) (brow (rowF A (2 * b))) = true ∧
      lexLt (brow (rowF A (2 * b))) (brow (rowF A (2 * a))) = false := by
  have hc : baseCol A b < WW A.length := by have := baseCol_lt A hb; unfold WW; omega
  have hlt : baseCol A b + kk A.length ≤ baseCol A a := by
    unfold baseCol baseB
    have : 2 * A.length - 1 - b + 1 ≤ 2 * A.length - 1 - a := by omega
    calc kk A.length * (2 * A.length - 1 - b) + kk A.length
        = kk A.length * (2 * A.length - 1 - b + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  apply lexLt_brow_first _ _ ⟨baseCol A b, hc⟩
  · intro i hi
    by_contra h
    have := (entry_C_ge A ha (by simpa [rowF] using h)).1
    have := Fin.le_def.1 hi; simp at this
    have := kk_ge_two A
    omega
  · intro i hi
    by_contra h
    have := (entry_C_ge A hb (by simpa [rowF] using h)).1
    have := Fin.lt_def.1 hi; simp at this
    omega
  · exact entry_C_baseCol A hb

theorem lexLt_Y_Y {s t : ℕ} (hs : s < pp A.length) (ht : t < pp A.length) (hst : s < t) :
    lexLt (brow (rowF A (4 * A.length + 1 + 2 * s))) (brow (rowF A (4 * A.length + 1 + 2 * t))) =
        true ∧
      lexLt (brow (rowF A (4 * A.length + 1 + 2 * t)))
        (brow (rowF A (4 * A.length + 1 + 2 * s))) = false := by
  apply lexLt_brow_first _ _ ⟨mm A.length + pp A.length - 1 - t, by unfold WW; omega⟩
  · intro i hi
    have := Fin.le_def.1 hi; simp only at this
    simp only [rowF, entry_Y A hs, beq_eq_false_iff_ne, ne_eq]
    omega
  · intro i hi
    have := Fin.lt_def.1 hi; simp only at this
    simp only [rowF, entry_Y A ht, beq_eq_false_iff_ne, ne_eq]
    omega
  · simp [rowF, entry_Y A ht]

theorem lexLt_Y_C {t a : ℕ} (ht : t < pp A.length) (ha : a < 2 * A.length) :
    lexLt (brow (rowF A (4 * A.length + 1 + 2 * t))) (brow (rowF A (2 * a))) = true ∧
      lexLt (brow (rowF A (2 * a))) (brow (rowF A (4 * A.length + 1 + 2 * t))) = false := by
  have hc := baseCol_lt A ha
  apply lexLt_brow_first _ _ ⟨baseCol A a, by unfold WW; omega⟩
  · intro i hi
    have := Fin.le_def.1 hi; simp only at this
    simp only [rowF, entry_Y A ht, beq_eq_false_iff_ne, ne_eq]
    omega
  · intro i hi
    by_contra h
    have := (entry_C_ge A ha (by simpa [rowF] using h)).1
    have := Fin.lt_def.1 hi; simp at this
    omega
  · exact entry_C_baseCol A ha

theorem keySL_C {a : ℕ} (ha : a < 2 * A.length) : keySL A (2 * a) = pp A.length + a := by
  unfold keySL; rw [if_pos (by omega)]; omega

theorem keySL_Y (t : ℕ) : keySL A (4 * A.length + 1 + 2 * t) = t := by
  unfold keySL; rw [if_neg (by omega)]; omega

/-- For `r_Sum` and `r_Lex`, test rows precede each other in the order of `keySL`. -/
theorem precedes_SL (r : Param) (hr : r = .sum ∨ r = .lex) {i j : ℕ} (hi : isTest A.length i)
    (hj : isTest A.length j) (hne : j ≠ i) :
    (ahead r (brow (rowF A j)) (brow (rowF A i)) ||
        (!ahead r (brow (rowF A i)) (brow (rowF A j)) && decide (j < i))) = true ↔
      keySL A j < keySL A i := by
  rcases hr with rfl | rfl
  · simp only [ahead, rowSum_brow]
    have hY : ∀ {t}, t < pp A.length → ((Finset.univ.filter fun c =>
        rowF A (4 * A.length + 1 + 2 * t) c = true).card : ℚ) = 1 := fun ht => by
      rw [card_rowF_Y A ht]; simp
    have hC : ∀ {a}, a < 2 * A.length → ((Finset.univ.filter fun c =>
        rowF A (2 * a) c = true).card : ℚ) = kk A.length * (A.length + 1) := fun ha => by
      rw [card_rowF_C A ha]; push_cast; ring
    have hk : (1 : ℚ) < kk A.length * (A.length + 1) := by
      have := kk_ge_two A
      have : (2 : ℚ) ≤ kk A.length := by exact_mod_cast this
      nlinarith
    rcases test_cases A hi with ⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩ <;>
    rcases test_cases A hj with ⟨b, hb, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [hC ha, hC hb, keySL_C A ha, keySL_C A hb]; simp <;> omega
    · rw [hC ha, hY hs, keySL_C A ha, keySL_Y]; simp [hk] <;> omega
    · rw [hY ht, hC hb, keySL_Y, keySL_C A hb]; simp [hk, not_lt.2 hk.le] <;> omega
    · rw [hY ht, hY hs, keySL_Y, keySL_Y]; simp <;> omega
  · simp only [ahead]
    rcases test_cases A hi with ⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩ <;>
    rcases test_cases A hj with ⟨b, hb, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [keySL_C A ha, keySL_C A hb]
      rcases lt_trichotomy b a with h | h | h
      · simp [(lexLt_C_C A hb ha h).1]; omega
      · subst h; exact absurd rfl hne
      · simp [(lexLt_C_C A ha hb h).1, (lexLt_C_C A ha hb h).2]; omega
    · rw [keySL_C A ha, keySL_Y]
      simp [(lexLt_Y_C A hs ha).1]; omega
    · rw [keySL_Y, keySL_C A hb]
      simp [(lexLt_Y_C A ht hb).1, (lexLt_Y_C A ht hb).2]; omega
    · rw [keySL_Y, keySL_Y]
      rcases lt_trichotomy s t with h | h | h
      · simp [(lexLt_Y_Y A hs ht h).1]; omega
      · subst h; exact absurd rfl hne
      · simp [(lexLt_Y_Y A ht hs h).1, (lexLt_Y_Y A ht hs h).2]; omega

end

end Thm16
