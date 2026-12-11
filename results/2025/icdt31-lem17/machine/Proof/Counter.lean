import Mathlib

/-!
# A binary counter, least significant bit first

`inc c` flips every bit of `c` all of whose lower bits are one: the successor of `c` modulo
`2 ^ K` on its first `K` bits.
-/

namespace Proof

/-- The successor of a counter. -/
def inc (c : ℕ → Bool) : ℕ → Bool := fun k => if ∀ j < k, c j = true then !c k else c k

/-- The value of the first `K` bits of a counter. -/
def cval (K : ℕ) (c : ℕ → Bool) : ℕ := ∑ j ∈ Finset.range K, if c j then 2 ^ j else 0

/-- The counter after `i` increments from zero. -/
def cnt : ℕ → ℕ → Bool
  | 0 => fun _ => false
  | i + 1 => inc (cnt i)

theorem cval_succ (K : ℕ) (c : ℕ → Bool) :
    cval (K + 1) c = cval K c + if c K then 2 ^ K else 0 := by
  simp [cval, Finset.sum_range_succ]

theorem cval_lt (K : ℕ) (c : ℕ → Bool) : cval K c < 2 ^ K := by
  induction K with
  | zero => simp [cval]
  | succ K ih =>
    rw [cval_succ, pow_succ]
    split_ifs <;> omega

theorem cval_congr {K : ℕ} {c c' : ℕ → Bool} (h : ∀ j < K, c j = c' j) : cval K c = cval K c' :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)]

theorem cval_allFalse {K : ℕ} {c : ℕ → Bool} (h : ∀ j < K, c j = false) : cval K c = 0 :=
  Finset.sum_eq_zero fun j hj => by simp [h j (Finset.mem_range.1 hj)]

theorem cval_allTrue {K : ℕ} {c : ℕ → Bool} (h : ∀ j < K, c j = true) : cval K c = 2 ^ K - 1 := by
  induction K with
  | zero => simp [cval]
  | succ K ih =>
    rw [cval_succ, ih fun j hj => h j (by omega), ite_eq_left_of_eq_true _ _ (eq_true (h K (by omega))),
      pow_succ]
    have := Nat.one_le_two_pow (n := K)
    omega

theorem inc_congr {K : ℕ} {c c' : ℕ → Bool} (h : ∀ j < K, c j = c' j) :
    ∀ j < K, inc c j = inc c' j := by
  intro j hj
  have hall : (∀ i < j, c i = true) ↔ (∀ i < j, c' i = true) :=
    forall₂_congr fun i hi => by rw [h i (by omega)]
  simp only [inc, hall, h j hj]

theorem cval_inc {K : ℕ} {c : ℕ → Bool} (h : ∃ j < K, c j = false) :
    cval K (inc c) = cval K c + 1 := by
  induction K with
  | zero => obtain ⟨j, hj, -⟩ := h; omega
  | succ K ih =>
    by_cases hK : ∃ j < K, c j = false
    · have hinc : inc c K = c K := by
        obtain ⟨j, hj, hcj⟩ := hK
        simp only [inc]
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun hall => by simp [hall j hj] at hcj)]
      rw [cval_succ, cval_succ, ih hK, hinc]
      omega
    · have hK : ∀ j < K, c j = true := fun j hj => by
        by_contra hne
        exact hK ⟨j, hj, by simpa using hne⟩
      have hcK : c K = false := by
        obtain ⟨j, hj, hcj⟩ := h
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · simp [hK j hj] at hcj
        · exact hcj
      have hincK : inc c K = true := by simp [inc, eq_true hK, hcK]
      have hinc : ∀ j < K, inc c j = false := fun j hj => by
        have hall : ∀ i < j, c i = true := fun i hi => hK i (by omega)
        simp [inc, eq_true hall, hK j hj]
      rw [cval_succ, cval_succ, cval_allFalse hinc, cval_allTrue hK, hcK, hincK]
      have := Nat.one_le_two_pow (n := K)
      simp
      omega

theorem allTrue_of_cval {K : ℕ} {c : ℕ → Bool} (h : cval K c = 2 ^ K - 1) :
    ∀ j < K, c j = true := by
  by_contra hne
  push Not at hne
  obtain ⟨j, hj, hcj⟩ := hne
  have h1 := cval_inc (c := c) ⟨j, hj, by simpa using hcj⟩
  have h2 := cval_lt K (inc c)
  omega

theorem cval_cnt {K i : ℕ} (h : i < 2 ^ K) : cval K (cnt i) = i := by
  induction i with
  | zero => exact cval_allFalse fun _ _ => rfl
  | succ i ih =>
    have ih := ih (by omega)
    have hex : ∃ j < K, cnt i j = false := by
      by_contra hne
      push Not at hne
      have := cval_allTrue (c := cnt i) (K := K) fun j hj => by simpa using hne j hj
      omega
    show cval K (inc (cnt i)) = i + 1
    rw [cval_inc hex, ih]

theorem cnt_allTrue {K i : ℕ} (h : i < 2 ^ K) (hall : ∀ j < K, cnt i j = true) :
    i = 2 ^ K - 1 := by
  rw [← cval_cnt h, cval_allTrue hall]

theorem cnt_allTrue_of_eq {K i : ℕ} (hK : i = 2 ^ K - 1) : ∀ j < K, cnt i j = true :=
  allTrue_of_cval (by rw [cval_cnt (by have := Nat.one_le_two_pow (n := K); omega), hK])

end Proof
