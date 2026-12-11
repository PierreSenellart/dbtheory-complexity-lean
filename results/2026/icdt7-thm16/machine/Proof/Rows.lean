import Proof.Layout
import Proof.Blocks

/-! Facts about the rows of the query matrix. -/

namespace Thm16

open Problem

section

variable (A : List (List Bool))

theorem query_length : (query A).length = NN A.length := by simp [query]

theorem query_ne_nil : query A ≠ [] := by
  intro h; have := query_length A; rw [h] at this; unfold NN at this; simp at this

theorem query_rows : ∀ row ∈ query A, row.length = WW A.length := by
  intro row h; simp only [query, List.mem_map] at h; obtain ⟨i, _, rfl⟩ := h; simp

theorem query_get (i : Fin (query A).length) :
    (query A).get i = (List.range (WW A.length)).map (entry A i) := by
  rw [List.get_eq_getElem]
  have : ∀ (l : List (List Bool)) (hl : l = query A) (h : (i : ℕ) < l.length),
      l[(i : ℕ)] = (List.range (WW A.length)).map (entry A i) := by
    intro l hl h; subst hl; simp [query]
  exact this _ rfl _

theorem weightRow_map {W : ℕ} (g : ℕ → Bool) (w : Fin W → Bool) :
    weightRow ((List.range W).map g) (weightVector w) = brow (fun c : Fin W => g c && w c) := by
  unfold weightRow weightVector brow
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    cases g k <;> cases w ⟨k, by simpa using h2⟩ <;> simp [bitToRat]

theorem weightedRows_query (w : Fin (WW A.length) → Bool) (i : Fin (query A).length) :
    weightedRows (query A) (weightVector w) i = brow (fun c => entry A i c && w c) := by
  simp only [weightedRows, query_get, weightRow_map]

theorem replicate_eq (W : ℕ) : List.replicate W (1 : ℚ) = weightVector (fun _ : Fin W => true) := by
  simp [weightVector, bitToRat, List.ofFn_const]

/-! ### Entries -/

theorem entry_nontest {i : ℕ} (h : ¬isTest A.length i) (c : ℕ) : entry A i c = false := by
  unfold isTest at h; unfold entry
  split_ifs with h1 h2 h3
  · have : i % 2 ≠ 0 := fun h' => h (Or.inl ⟨h1, h'⟩)
    simp [this]
  · rfl
  · have : (i - 4 * A.length - 1) % 2 ≠ 0 := fun h' => h (Or.inr ⟨by omega, h3, h'⟩)
    simp [this]
  · rfl

theorem entry_C {a : ℕ} (ha : a < 2 * A.length) (c : ℕ) :
    entry A (2 * a) c = (decide (c < mm A.length) && inC A a (c / kk A.length)) := by
  unfold entry
  rw [if_pos (by omega)]
  simp [show 2 * a / 2 = a by omega]

theorem entry_Y {t : ℕ} (ht : t < pp A.length) (c : ℕ) :
    entry A (4 * A.length + 1 + 2 * t) c = (c == mm A.length + pp A.length - 1 - t) := by
  unfold entry
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp [show (4 * A.length + 1 + 2 * t - 4 * A.length - 1) / 2 = t by omega,
    show (4 * A.length + 1 + 2 * t - 4 * A.length - 1) % 2 = 0 by omega]

theorem test_cases {i : ℕ} (h : isTest A.length i) :
    (∃ a < 2 * A.length, i = 2 * a) ∨ (∃ t < pp A.length, i = 4 * A.length + 1 + 2 * t) := by
  unfold isTest at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · left; exact ⟨i / 2, by omega, by omega⟩
  · right; exact ⟨(i - 4 * A.length - 1) / 2, by omega, by omega⟩

theorem isTest_C {a : ℕ} (ha : a < 2 * A.length) : isTest A.length (2 * a) := by
  unfold isTest; left; omega

theorem isTest_Y {t : ℕ} (ht : t < pp A.length) : isTest A.length (4 * A.length + 1 + 2 * t) := by
  unfold isTest; right; omega

theorem mm_eq : mm A.length = nb A.length * kk A.length := rfl

theorem kk_ge_two : 2 ≤ kk A.length := by unfold kk; omega

/-- The first column of the base block of `a`. -/
def baseCol (a : ℕ) : ℕ := kk A.length * baseB A.length a

theorem baseCol_lt {a : ℕ} (ha : a < 2 * A.length) : baseCol A a < mm A.length := by
  unfold baseCol mm
  have := baseB_lt A ha
  have h2 : baseB A.length a < nb A.length := by unfold nb; omega
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_pos_right h2 (by unfold kk; omega)

theorem entry_C_baseCol {a : ℕ} (ha : a < 2 * A.length) : entry A (2 * a) (baseCol A a) = true := by
  rw [entry_C A ha]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨baseCol_lt A ha, ?_⟩
  have : baseCol A a / kk A.length = baseB A.length a := by
    unfold baseCol; exact Nat.mul_div_cancel_left _ (by unfold kk; omega)
  rw [this, inC_iff A ha (by have := baseB_lt A ha; unfold nb; omega)]
  exact Or.inl rfl

/-- Every one of the clause row `a` is at or after its base column. -/
theorem entry_C_ge {a c : ℕ} (ha : a < 2 * A.length) (h : entry A (2 * a) c = true) :
    baseCol A a ≤ c ∧ c < mm A.length := by
  rw [entry_C A ha] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.1⟩
  have hb : c / kk A.length < nb A.length := by
    apply Nat.div_lt_of_lt_mul; have := h.1; unfold mm at this; linarith [mul_comm (nb A.length) (kk A.length)]
  rcases (inC_iff A ha hb).1 h.2 with h' | ⟨w, hw, h'⟩
  · unfold baseCol; rw [← h']; exact Nat.mul_div_le c _
  · have h1 := Xb_ge A ha hw
    have h2 := baseB_lt A ha
    unfold baseCol
    calc kk A.length * baseB A.length a ≤ kk A.length * (c / kk A.length) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ c := Nat.mul_div_le c _

theorem test_nonzero {i : ℕ} (h : isTest A.length i) : ∃ c < WW A.length, entry A i c = true := by
  rcases test_cases A h with ⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩
  · exact ⟨baseCol A a, by have := baseCol_lt A ha; unfold WW; omega, entry_C_baseCol A ha⟩
  · exact ⟨mm A.length + pp A.length - 1 - t, by unfold WW; omega, by simp [entry_Y A ht]⟩

end

end Thm16
