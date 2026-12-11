import Proof.CheckDef

/-!
# Arithmetic and list facts used by the cost bounds and the correctness proofs
-/

namespace Proof

open Problem Spec Turing.MultiTapeTM

theorem two_pow_ge (s : ℕ) (hs : 1 ≤ s) : 4 * s ≤ 2 ^ (s - 1) + 12 := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.lt_or_ge s 5 with h | h
    · interval_cases s <;> simp
    · have := ih (by omega)
      have h2 : 2 ^ (s + 1 - 1) = 2 * 2 ^ (s - 1) := by
        rw [show s + 1 - 1 = (s - 1) + 1 by omega, pow_succ]; ring
      have h3 : 2 ^ 4 ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

theorem four_size_le (n : ℕ) : 4 * Nat.size n ≤ n + 12 := by
  rcases Nat.eq_zero_or_pos (Nat.size n) with h | h
  · omega
  · have h1 : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.1 (by omega)
    have := two_pow_ge (Nat.size n) h
    omega

theorem size_add_le (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ Nat.size a ≤ 2 ^ (Nat.size a + Nat.size b) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ Nat.size b ≤ 2 ^ (Nat.size a + Nat.size b) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

theorem size_mono {a b : ℕ} (h : a ≤ b) : Nat.size a ≤ Nat.size b := Nat.size_le_size h

theorem length_encNat' (n : ℕ) : (encNat n).length = Nat.size n := by
  simp [Nat.size_eq_bits_len]

theorem filter_zipIdx_lt {α : Type} :
    ∀ (L : List α) (n m : ℕ),
      ((L.zipIdx n).filter fun q => decide (q.2 < m)).map Prod.fst = L.take (m - n)
  | [], _, _ => by simp
  | a :: L, n, m => by
    rw [List.zipIdx_cons, List.filter_cons]
    by_cases h : n < m
    · simp only [h, decide_true, ite_true, List.map_cons]
      rw [filter_zipIdx_lt L (n + 1) m, show m - n = (m - (n + 1)) + 1 by omega, List.take_succ_cons]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      rw [filter_zipIdx_lt L (n + 1) m, show m - n = 0 by omega, show m - (n + 1) = 0 by omega]
      simp

theorem filter_zipIdx_ge {α : Type} :
    ∀ (L : List α) (n m : ℕ),
      ((L.zipIdx n).filter fun q => decide (m ≤ q.2)).map Prod.fst = L.drop (m - n)
  | [], _, _ => by simp
  | a :: L, n, m => by
    rw [List.zipIdx_cons, List.filter_cons]
    by_cases h : m ≤ n
    · simp only [h, decide_true, ite_true, List.map_cons]
      rw [filter_zipIdx_ge L (n + 1) m, show m - n = 0 by omega, show m - (n + 1) = 0 by omega]
      simp
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      rw [filter_zipIdx_ge L (n + 1) m, show m - n = (m - (n + 1)) + 1 by omega,
        List.drop_succ_cons]

theorem takeB_eq {α : Type} (k : ℕ) (L : List α) : takeB k L = L.take k := by
  rw [takeB, show L.zipIdx = L.zipIdx 0 from rfl, filter_zipIdx_lt, Nat.sub_zero]

theorem dropB_eq {α : Type} (k : ℕ) (L : List α) : dropB k L = L.drop k := by
  rw [dropB, show L.zipIdx = L.zipIdx 0 from rfl, filter_zipIdx_ge, Nat.sub_zero]

theorem encList_flatten {α : Type} (e : α ↪ List Bool) (L : List (List α)) :
    encList e L.flatten = (L.map (encList e)).flatten := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [ih]

theorem length_encList_flatten {α : Type} (e : α ↪ List Bool) (L : List (List α)) :
    (encList e L.flatten).length = (L.map fun l => (encList e l).length).sum := by
  rw [encList_flatten, List.length_flatten, List.map_map]
  rfl

theorem length_encList' {α : Type} (e : α ↪ List Bool) (L : List α) :
    (encList e L).length = 2 * (L.map fun a => (e a).length).sum + L.length := by
  rw [length_encList]
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

theorem length_encList_cons {α : Type} (e : α ↪ List Bool) (a : α) (L : List α) :
    (encList e (a :: L)).length = 2 * (e a).length + 1 + (encList e L).length := by
  simp

theorem length_encList_append {α : Type} (e : α ↪ List Bool) (L M : List α) :
    (encList e (L ++ M)).length = (encList e L).length + (encList e M).length := by
  simp

theorem length_le_encList_of_mem {α : Type} (e : α ↪ List Bool) {L : List α} {a : α}
    (h : a ∈ L) : 2 * (e a).length + 1 ≤ (encList e L).length := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    rw [length_encList_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem length_encList_infix {α : Type} (e : α ↪ List Bool) {L M : List α} (h : L <:+: M) :
    (encList e L).length ≤ (encList e M).length := by
  obtain ⟨A, B, rfl⟩ := h
  simp only [length_encList_append]
  omega

end Proof
