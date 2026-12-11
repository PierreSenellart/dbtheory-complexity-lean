import Mathlib

/-!
# Binary numbers as bit sequences

`bv n x` is the number with bits `x 0, …, x (n - 1)`. Comparison, addition with
guessed carries, doubling and Horner multiplication, each characterized by
local conditions on bits (which is what a first-order formula can check).
-/

namespace Proof

/-- The value of the first `n` bits. -/
def bv (n : ℕ) (x : ℕ → Bool) : ℕ := ∑ i ∈ Finset.range n, if x i then 2 ^ i else 0

theorem bv_zero (x : ℕ → Bool) : bv 0 x = 0 := by simp [bv]

theorem bv_succ (n : ℕ) (x : ℕ → Bool) :
    bv (n + 1) x = bv n x + if x n then 2 ^ n else 0 := by
  simp [bv, Finset.sum_range_succ]

theorem bv_lt (n : ℕ) (x : ℕ → Bool) : bv n x < 2 ^ n := by
  induction n with
  | zero => simp [bv]
  | succ n ih =>
    rw [bv_succ, pow_succ]
    split_ifs <;> omega

theorem bv_congr {n : ℕ} {x y : ℕ → Bool} (h : ∀ i < n, x i = y i) : bv n x = bv n y := by
  simp only [bv]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem bv_eq_iff (n : ℕ) (x y : ℕ → Bool) : bv n x = bv n y ↔ ∀ i < n, x i = y i := by
  induction n with
  | zero => simp [bv]
  | succ n ih =>
    rw [bv_succ, bv_succ]
    have h1 := bv_lt n x
    have h2 := bv_lt n y
    constructor
    · intro h
      have hn : x n = y n := by
        cases hx : x n <;> cases hy : y n <;> simp [hx, hy] at h ⊢ <;> omega
      have : bv n x = bv n y := by rw [hn] at h; omega
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact (ih.mp this) i hi
      · exact hn
    · intro h
      rw [ih.mpr fun i hi => h i (by omega), h n (by omega)]

theorem bv_lt_iff (n : ℕ) (x y : ℕ → Bool) :
    bv n x < bv n y ↔ ∃ i < n, x i = false ∧ y i = true ∧ ∀ j, i < j → j < n → x j = y j := by
  induction n with
  | zero => simp [bv]
  | succ n ih =>
    rw [bv_succ, bv_succ]
    have h1 := bv_lt n x
    have h2 := bv_lt n y
    constructor
    · intro h
      cases hx : x n <;> cases hy : y n <;> simp only [hx, hy, if_true, if_false,
        Bool.false_eq_true] at h
      · obtain ⟨i, hi, a, b, c⟩ := ih.mp (by omega)
        exact ⟨i, by omega, a, b, fun j hj hjn => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hjn | rfl
          · exact c j hj hjn
          · rw [hx, hy]⟩
      · exact ⟨n, by omega, hx, hy, fun j hj hjn => by omega⟩
      · omega
      · obtain ⟨i, hi, a, b, c⟩ := ih.mp (by omega)
        exact ⟨i, by omega, a, b, fun j hj hjn => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hjn with hjn | rfl
          · exact c j hj hjn
          · rw [hx, hy]⟩
    · rintro ⟨i, hi, a, b, c⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · have e := c n hi (by omega)
        have := ih.mpr ⟨i, hi, a, b, fun j hj hjn => c j hj (by omega)⟩
        rw [e]; split_ifs <;> omega
      · rw [a, b]; simp; omega

/-- The bits of a number. -/
def bitsOf (m : ℕ) : ℕ → Bool := fun i => m.testBit i

theorem bv_bitsOf {n m : ℕ} (h : m < 2 ^ n) : bv n (bitsOf m) = m := by
  induction n generalizing m with
  | zero => simp at h; simp [bv, h]
  | succ n ih =>
    rw [bv_succ]
    have hm : m % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
    have e1 : bv n (bitsOf m) = bv n (bitsOf (m % 2 ^ n)) :=
      bv_congr fun i hi => by simp [bitsOf, Nat.testBit_mod_two_pow, hi]
    rw [e1, ih hm]
    have : m = m % 2 ^ n + 2 ^ n * (m / 2 ^ n) := (Nat.mod_add_div m (2 ^ n)).symm
    have hq : m / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at h; linarith
    have hb : bitsOf m n = decide (m / 2 ^ n % 2 = 1) := by
      simp only [bitsOf, Nat.testBit, Nat.shiftRight_eq_div_pow]
      rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with h0 | h0 <;> simp [h0, Nat.one_and_eq_mod_two]
    rw [hb]
    interval_cases hq' : m / 2 ^ n <;> simp at this ⊢ <;> omega

/-! ### Addition -/

/-- Majority. -/
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
/-- Exclusive or of three bits. -/
def xor3 (a b c : Bool) : Bool := Bool.xor a (Bool.xor b c)

theorem maj_xor3 (a b c : Bool) :
    (if xor3 a b c then 1 else 0) + 2 * (if maj a b c then 1 else 0) =
      (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The carries of the sum of two bit sequences. -/
def carry (x y : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | i + 1 => maj (x i) (y i) (carry x y i)

/-- The sum bits. -/
def sumBits (x y : ℕ → Bool) : ℕ → Bool := fun i => xor3 (x i) (y i) (carry x y i)

theorem carry_inv (x y : ℕ → Bool) (n : ℕ) :
    bv n (sumBits x y) + (if carry x y n then 2 ^ n else 0) = bv n x + bv n y := by
  induction n with
  | zero => simp [bv, carry]
  | succ n ih =>
    rw [bv_succ, bv_succ, bv_succ]
    simp only [carry, sumBits]
    have hp : (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [hp]
    by_cases hx : x n <;> by_cases hy : y n <;> by_cases hc : carry x y n <;>
      simp_all [maj, xor3] <;> omega

/-- **Addition with guessed carries**: if the carries `c` and the sum `s` satisfy
the local conditions on the first `n` bits and there is no final carry, then
`s` is the sum. -/
theorem add_check {n : ℕ} {x y s c : ℕ → Bool} (h0 : c 0 = false)
    (hc : ∀ i < n, c (i + 1) = maj (x i) (y i) (c i))
    (hs : ∀ i < n, s i = xor3 (x i) (y i) (c i)) (hn : c n = false) :
    bv n s = bv n x + bv n y := by
  have hcc : ∀ i ≤ n, c i = carry x y i := by
    intro i hi
    induction i with
    | zero => simp [h0, carry]
    | succ i ih => rw [hc i (by omega), ih (by omega)]; rfl
  have := carry_inv x y n
  rw [← hcc n le_rfl, hn] at this
  simp only [Bool.false_eq_true, if_false, add_zero] at this
  rw [← this]
  exact bv_congr fun i hi => by rw [hs i hi, hcc i hi.le]; rfl

theorem carry_n_false {n : ℕ} {x y : ℕ → Bool} (h : bv n x + bv n y < 2 ^ n) :
    carry x y n = false := by
  have := carry_inv x y n
  by_contra hc
  simp only [Bool.not_eq_false] at hc
  rw [hc] at this
  simp at this
  omega

theorem bv_sumBits {n : ℕ} {x y : ℕ → Bool} (h : bv n x + bv n y < 2 ^ n) :
    bv n (sumBits x y) = bv n x + bv n y := by
  have := carry_inv x y n
  rw [carry_n_false h] at this
  simpa using this

/-! ### Doubling -/

/-- The bits shifted up by one. -/
def dbl (x : ℕ → Bool) : ℕ → Bool := fun i => if i = 0 then false else x (i - 1)

theorem bv_dbl_succ (n : ℕ) (x : ℕ → Bool) : bv (n + 1) (dbl x) = 2 * bv n x := by
  induction n with
  | zero => simp [bv, dbl]
  | succ n ih =>
    rw [bv_succ, ih, bv_succ]
    simp only [dbl, show n + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
    split_ifs <;> simp [pow_succ] <;> ring

theorem bv_dbl {n : ℕ} {x : ℕ → Bool} (h : n = 0 ∨ x (n - 1) = false) :
    bv n (dbl x) = 2 * bv n x := by
  rcases n with _ | n
  · simp [bv]
  · have hx : x n = false := by simpa using h
    rw [bv_dbl_succ, bv_succ, hx]; simp

/-! ### Horner multiplication -/

/-- The value of the bits `r, …, K - 1` of `y`, shifted down by `r`. -/
def tv (K : ℕ) (y : ℕ → Bool) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico r K, if y i then 2 ^ (i - r) else 0

theorem tv_K (K : ℕ) (y : ℕ → Bool) : tv K y K = 0 := by simp [tv]

theorem tv_step {K : ℕ} (y : ℕ → Bool) {r : ℕ} (hr : r < K) :
    tv K y r = (if y r then 1 else 0) + 2 * tv K y (r + 1) := by
  simp only [tv]
  rw [Finset.sum_eq_sum_Ico_succ_bot hr, Finset.mul_sum]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro i hi
    have := (Finset.mem_Ico.mp hi).1
    split_ifs
    · rw [← pow_succ']; congr 1; omega
    · rfl

theorem tv_zero (K : ℕ) (y : ℕ → Bool) : tv K y 0 = bv K y := by
  simp only [tv, bv, Nat.sub_zero, Finset.range_eq_Ico]

/-- The row before row `r` of the tableau: twice row `r + 1`, or zero. -/
def prevRow (K : ℕ) (R : ℕ → ℕ → Bool) (r : ℕ) : ℕ → Bool :=
  if r + 1 = K then fun _ => false else dbl (R (r + 1))

/-- The addend of row `r`. -/
def addend (y X : ℕ → Bool) (r : ℕ) : ℕ → Bool := fun i => y r && X i

/-- The local conditions of a Horner tableau with rows `R` and carries `C`. -/
def HornerOK (n K : ℕ) (y X : ℕ → Bool) (R C : ℕ → ℕ → Bool) : Prop :=
  ∀ r < K, C r 0 = false ∧
    (∀ i < n, C r (i + 1) = maj (prevRow K R r i) (addend y X r i) (C r i)) ∧
    (∀ i < n, R r i = xor3 (prevRow K R r i) (addend y X r i) (C r i)) ∧
    C r n = false ∧ (r + 1 < K → 0 < n → R (r + 1) (n - 1) = false)

theorem bv_addend (n : ℕ) (y X : ℕ → Bool) (r : ℕ) :
    bv n (addend y X r) = (if y r then 1 else 0) * bv n X := by
  unfold addend
  cases y r
  · simp [bv]
  · simp

theorem tv_succ_le (K : ℕ) (y : ℕ → Bool) (r : ℕ) : tv K y (r + 1) ≤ tv K y r := by
  by_cases hr : r < K
  · rw [tv_step y hr]; omega
  · simp [tv, Finset.Ico_eq_empty_of_le (show K ≤ r + 1 by omega)]

theorem tv_le_bv (K : ℕ) (y : ℕ → Bool) : ∀ r, tv K y r ≤ bv K y
  | 0 => (tv_zero K y).le
  | r + 1 => (tv_succ_le K y r).trans (tv_le_bv K y r)

theorem bv_dbl_of {n : ℕ} {x : ℕ → Bool} (h : 0 < n → x (n - 1) = false) :
    bv n (dbl x) = 2 * bv n x :=
  bv_dbl (if hn : n = 0 then Or.inl hn else Or.inr (h (by omega)))

theorem horner_sound {n K : ℕ} {y X : ℕ → Bool} {R C : ℕ → ℕ → Bool}
    (h : HornerOK n K y X R C) : ∀ r < K, bv n (R r) = tv K y r * bv n X := by
  intro r hr
  induction' hk : K - r with k ih generalizing r
  · omega
  · obtain ⟨h0, hc, hs, hn, htop⟩ := h r hr
    have hadd := add_check h0 hc hs hn
    rw [hadd, tv_step y hr, bv_addend]
    by_cases hK : r + 1 = K
    · have hp : prevRow K R r = fun _ => false := by simp [prevRow, hK]
      rw [hp, hK, tv_K]; simp [bv]
    · have hp : prevRow K R r = dbl (R (r + 1)) := by simp [prevRow, hK]
      rw [hp, bv_dbl_of (htop (by omega)), ih (r + 1) (by omega) (by omega)]
      ring

theorem horner_exists {n K : ℕ} (y X : ℕ → Bool) (hb : bv K y * bv n X < 2 ^ n) :
    HornerOK n K y X (fun r => bitsOf (tv K y r * bv n X))
      (fun r => carry (prevRow K (fun r => bitsOf (tv K y r * bv n X)) r) (addend y X r)) := by
  set R : ℕ → ℕ → Bool := fun r => bitsOf (tv K y r * bv n X)
  have htv : ∀ r, tv K y r * bv n X < 2 ^ n := fun r =>
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (tv_le_bv K y r)) hb
  have hRv : ∀ r, bv n (R r) = tv K y r * bv n X := fun r => bv_bitsOf (htv r)
  intro r hr
  have hstep : (if y r then 1 else 0) * bv n X + 2 * (tv K y (r + 1) * bv n X) =
      tv K y r * bv n X := by
    rw [tv_step y hr]; ring
  have hprev : bv n (prevRow K R r) = 2 * (tv K y (r + 1) * bv n X) ∧
      (r + 1 < K → 0 < n → R (r + 1) (n - 1) = false) := by
    by_cases hK : r + 1 = K
    · simp only [prevRow, hK]
      rw [tv_K]; simp [bv]
    · have hlt : 2 * (tv K y (r + 1) * bv n X) < 2 ^ n := by
        have := htv r; omega
      have htop : 0 < n → R (r + 1) (n - 1) = false := by
        intro hn
        simp only [R, bitsOf]
        apply Nat.testBit_eq_false_of_lt
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [pow_succ] at hlt
        simp only [Nat.add_sub_cancel]
        omega
      have hp : prevRow K R r = dbl (R (r + 1)) := by simp [prevRow, hK]
      refine ⟨?_, fun _ => htop⟩
      rw [hp, bv_dbl_of htop, hRv]
  have hsum : bv n (prevRow K R r) + bv n (addend y X r) < 2 ^ n := by
    rw [hprev.1, bv_addend]
    have := htv r
    omega
  refine ⟨rfl, fun i hi => rfl, fun i hi => ?_, carry_n_false hsum, hprev.2⟩
  have e := bv_sumBits hsum
  have e2 : bv n (R r) = bv n (sumBits (prevRow K R r) (addend y X r)) := by
    rw [e, hRv, hprev.1, bv_addend]; omega
  exact (bv_eq_iff n _ _).mp e2 i hi

end Proof
