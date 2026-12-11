import Problem

/-!
# The aggregate functions on bags of zeros and ones
-/

namespace Problem

/-- The bag with `z` zeros and `o` ones. -/
def bag01 (z o : ℕ) : Multiset ℚ := Multiset.replicate z 0 + Multiset.replicate o 1

theorem sort_bag01 (z o : ℕ) :
    (bag01 z o).sort (· ≤ ·) = List.replicate z 0 ++ List.replicate o 1 := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact Multiset.pairwise_sort _ _
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_replicate.2 (Or.inr le_rfl)
    · exact List.pairwise_replicate.2 (Or.inr le_rfl)
    · intro a ha b hb
      rw [List.eq_of_mem_replicate ha, List.eq_of_mem_replicate hb]
      norm_num
  · rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    simp [bag01, ← Multiset.coe_add, Multiset.coe_replicate]

theorem ithSmallest_bag01 (z o i : ℕ) :
    ithSmallest (bag01 z o) i = if i - 1 < z then 0 else if i - 1 < z + o then 1 else 0 := by
  unfold ithSmallest
  rw [sort_bag01]
  split_ifs with h1 h2
  · rw [List.getD_eq_getElem _ _ (by simp; omega)]
    rw [List.getElem_append_left (by simpa using h1)]
    simp
  · rw [List.getD_eq_getElem _ _ (by simp; omega)]
    rw [List.getElem_append_right (by simp; omega)]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem card_bag01 (z o : ℕ) : Multiset.card (bag01 z o) = z + o := by simp [bag01]

theorem bag01_eq_zero_iff (z o : ℕ) : bag01 z o = 0 ↔ z + o = 0 := by
  rw [← Multiset.card_eq_zero, card_bag01]

theorem avg_bag01 (z o : ℕ) :
    Agg.avg.eval (bag01 z o) = if z + o = 0 then 0 else (o : ℚ) / (z + o : ℕ) := by
  simp only [Agg.eval]
  by_cases h : z + o = 0
  · rw [if_pos ((bag01_eq_zero_iff z o).2 h), if_pos h]
  · rw [if_neg (mt (bag01_eq_zero_iff z o).1 h), if_neg h, card_bag01]
    simp [bag01, Multiset.sum_replicate]

/-- `Qnt_q` on `z` zeros and `o` ones is `0` when `q (z + o) < z`. -/
theorem qnt_bag01_zero {q : ℚ} (hq : 0 < q ∧ q < 1) {z o : ℕ} (hn : z + o ≠ 0)
    (h : q * ((z + o : ℕ) : ℚ) < z) : (Agg.qnt q).eval (bag01 z o) = 0 := by
  simp only [Agg.eval]
  rw [if_neg (by rw [bag01_eq_zero_iff]; exact hn), card_bag01, ithSmallest_bag01,
    ithSmallest_bag01]
  have hpos : 0 < q * ((z + o : ℕ) : ℚ) := mul_pos hq.1 (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have h1 : (⌊q * ((z + o : ℕ) : ℚ) + 1⌋).toNat ≤ z := by
    have : ⌊q * ((z + o : ℕ) : ℚ) + 1⌋ ≤ z := by
      rw [Int.floor_le_iff]; push_cast at h ⊢; linarith
    omega
  have h2 : (⌈q * ((z + o : ℕ) : ℚ)⌉).toNat ≤ z := by
    have : ⌈q * ((z + o : ℕ) : ℚ)⌉ ≤ z := by
      rw [Int.ceil_le]; push_cast at h ⊢; linarith
    omega
  have hz : 0 < z := by
    have : (0 : ℚ) < z := lt_trans hpos h
    exact_mod_cast this
  rw [if_pos (by omega), if_pos (by omega)]
  norm_num

/-- `Qnt_q` on `z` zeros and `o` ones is `1` when `q (z + o) > z`. -/
theorem qnt_bag01_one {q : ℚ} (hq : 0 < q ∧ q < 1) {z o : ℕ} (hn : z + o ≠ 0)
    (h : (z : ℚ) < q * ((z + o : ℕ) : ℚ)) : (Agg.qnt q).eval (bag01 z o) = 1 := by
  simp only [Agg.eval]
  rw [if_neg (by rw [bag01_eq_zero_iff]; exact hn), card_bag01, ithSmallest_bag01,
    ithSmallest_bag01]
  have hn' : (0 : ℚ) < ((z + o : ℕ) : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlt : q * ((z + o : ℕ) : ℚ) < ((z + o : ℕ) : ℚ) := by nlinarith
  have h1 : z < (⌈q * ((z + o : ℕ) : ℚ)⌉).toNat := by
    have : (z : ℤ) < ⌈q * ((z + o : ℕ) : ℚ)⌉ := by
      rw [Int.lt_ceil]; exact_mod_cast h
    omega
  have h2 : (⌈q * ((z + o : ℕ) : ℚ)⌉).toNat ≤ z + o := by
    have : ⌈q * ((z + o : ℕ) : ℚ)⌉ ≤ ((z + o : ℕ) : ℤ) := by
      rw [Int.ceil_le]; push_cast at hlt ⊢; linarith
    omega
  have h3 : z < (⌊q * ((z + o : ℕ) : ℚ) + 1⌋).toNat := by
    have : (z : ℤ) < ⌊q * ((z + o : ℕ) : ℚ) + 1⌋ := by
      rw [Int.lt_iff_add_one_le, Int.le_floor]; push_cast at h ⊢; linarith
    omega
  have h4 : (⌊q * ((z + o : ℕ) : ℚ) + 1⌋).toNat ≤ z + o := by
    have : ⌊q * ((z + o : ℕ) : ℚ) + 1⌋ ≤ ((z + o : ℕ) : ℤ) := by
      rw [Int.floor_le_iff]; push_cast at hlt ⊢; linarith
    omega
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
  norm_num

theorem eval_replicate_one {α : Agg} (hα : α.Valid) (m : ℕ) :
    α.eval (Multiset.replicate m 1) = if m = 0 then 0 else 1 := by
  have hb : Multiset.replicate m (1 : ℚ) = bag01 0 m := by simp [bag01]
  rw [hb]
  cases α with
  | avg =>
    rw [avg_bag01]
    split_ifs with h1 h2 h2 <;> simp_all
  | qnt q =>
    split_ifs with h
    · subst h; simp [Agg.eval, bag01]
    · apply qnt_bag01_one hα (by omega)
      have : (0 : ℚ) < ((0 + m : ℕ) : ℚ) := by exact_mod_cast (show 0 < 0 + m by omega)
      simpa using mul_pos hα.1 this

end Problem
