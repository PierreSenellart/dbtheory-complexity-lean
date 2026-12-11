import Mathlib

/-!
# Diophantine-ness of binomial coefficients, factorials and some products

These are the auxiliary functions needed for the bounded quantifier theorem
(Davis, *Hilbert's tenth problem is unsolvable*, 1973).
-/

open Finset

namespace DPRM

theorem ofDigits_map_range (b : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    Nat.ofDigits b ((List.range m).map f) = ∑ i ∈ range m, f i * b ^ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Finset.sum_range_succ]
    simp [mul_comm]

/-- `C(n, k) = ⌊(u+1)^n / u^k⌋ mod u` for `u = 2^n + 1`. -/
theorem choose_eq (n k : ℕ) :
    n.choose k = ((2 ^ n + 2) ^ n / (2 ^ n + 1) ^ k) % (2 ^ n + 1) := by
  set u := 2 ^ n + 1 with hu
  have hu1 : 1 < u := by have := Nat.one_le_two_pow (n := n); omega
  set L := (List.range (n + 1)).map (n.choose ·) with hL
  have hlt : ∀ l ∈ L, l < u := by
    intro l hl
    simp only [hL, List.mem_map, List.mem_range] at hl
    obtain ⟨i, -, rfl⟩ := hl
    have := Nat.choose_le_two_pow n i
    omega
  have hval : Nat.ofDigits u L = (2 ^ n + 2) ^ n := by
    rw [hL, ofDigits_map_range, show 2 ^ n + 2 = u + 1 by omega, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [← hval, Nat.ofDigits_div_pow_eq_ofDigits_drop k (by omega) L hlt]
  rcases lt_or_ge k (n + 1) with hk | hk
  · have hd : L.drop k = n.choose k :: L.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hL]; omega)]
      simp [hL]
    rw [hd, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have := Nat.choose_le_two_pow n k
    omega
  · rw [List.drop_eq_nil_of_le (by simp [hL]; omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- A Bernoulli-type inequality: `(a+n)^k (a - k n) ≤ a^(k+1)`. -/
theorem bernoulli_aux (a n : ℤ) (ha : 0 ≤ a) (hn : 0 ≤ n) :
    ∀ k : ℕ, (a + n) ^ k * (a - k * n) ≤ a ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := bernoulli_aux a n ha hn k
    have hpos : 0 ≤ (a + n) ^ k := pow_nonneg (by linarith) k
    have h1 : (a + n) ^ (k + 1) * (a - ((k + 1 : ℕ) : ℤ) * n)
        ≤ (a + n) ^ k * (a * (a - k * n)) := by
      rw [pow_succ]
      push_cast
      have : (a + n) * (a - (k + 1) * n) ≤ a * (a - k * n) := by
        have e : (a + n) * (a - (k + 1) * n) = a * (a - k * n) - (k + 1) * n ^ 2 := by ring
        have : (0 : ℤ) ≤ (k + 1) * n ^ 2 := by positivity
        linarith
      calc (a + n) ^ k * (a + n) * (a - (k + 1) * n)
          = (a + n) ^ k * ((a + n) * (a - (k + 1) * n)) := by ring
        _ ≤ (a + n) ^ k * (a * (a - k * n)) := mul_le_mul_of_nonneg_left this hpos
    calc (a + n) ^ (k + 1) * (a - ((k + 1 : ℕ) : ℤ) * n)
        ≤ (a + n) ^ k * (a * (a - k * n)) := h1
      _ = a * ((a + n) ^ k * (a - k * n)) := by ring
      _ ≤ a * a ^ (k + 1) := mul_le_mul_of_nonneg_left ih ha
      _ = a ^ (k + 1 + 1) := by ring

/-- `n! = ⌊r^n / C(r, n)⌋` for `r = (n+1)^(n+2) + n`. -/
theorem factorial_eq (n : ℕ) :
    n.factorial = ((n + 1) ^ (n + 2) + n) ^ n / ((n + 1) ^ (n + 2) + n).choose n := by
  set a := (n + 1) ^ (n + 2) with ha
  set r := a + n with hr
  have hfpos := Nat.factorial_pos n
  -- key: (n! + 1) * n^2 < a
  have hkey : (n.factorial + 1) * n ^ 2 < a := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ha]
    · have h1 : n.factorial < (n + 1) ^ n :=
        lt_of_le_of_lt (Nat.factorial_le_pow n) (Nat.pow_lt_pow_left (by omega) (by omega))
      have h2 : n ^ 2 < (n + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      calc (n.factorial + 1) * n ^ 2 < (n + 1) ^ n * (n + 1) ^ 2 := by
            apply Nat.mul_lt_mul_of_le_of_lt (by omega) h2 (by positivity)
        _ = a := by rw [ha, ← pow_add]
  have hdesc : r.descFactorial n = n.factorial * r.choose n :=
    Nat.descFactorial_eq_factorial_mul_choose r n
  have hlow : a ^ n ≤ r.descFactorial n := by
    have := Nat.pow_sub_le_descFactorial r n
    calc a ^ n ≤ (r + 1 - n) ^ n := Nat.pow_le_pow_left (by omega) n
      _ ≤ _ := this
  have hup : r.descFactorial n ≤ r ^ n := Nat.descFactorial_le_pow r n
  -- n! * r^n < (n!+1) * a^n
  have hmain : n.factorial * r ^ n < (n.factorial + 1) * a ^ n := by
    have hb := bernoulli_aux (a : ℤ) (n : ℤ) (by positivity) (by positivity) n
    have hpos : (0 : ℤ) < (a : ℤ) - n * n := by
      have : (n : ℤ) * n ≤ (n.factorial + 1 : ℤ) * n ^ 2 := by
        have : (1 : ℤ) ≤ n.factorial + 1 := by have := hfpos; omega
        nlinarith
      have hk : ((n.factorial + 1) * n ^ 2 : ℕ) < (a : ℕ) := hkey
      have hk' : ((n.factorial + 1 : ℤ) * n ^ 2) < a := by exact_mod_cast hk
      linarith
    have hapos : (0 : ℤ) < (a : ℤ) ^ n := by
      have : (0 : ℤ) < a := by rw [ha]; positivity
      positivity
    have h1 : (n.factorial : ℤ) * (a + n) ^ n * (a - n * n) ≤ n.factorial * a ^ (n + 1) := by
      have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℤ) ≤ n.factorial)
      linarith [this]
    have h2 : (n.factorial : ℤ) * a ^ (n + 1) < (n.factorial + 1) * (a - n * n) * a ^ n := by
      have hk' : ((n.factorial + 1 : ℤ) * n ^ 2) < a := by exact_mod_cast hkey
      have : (n.factorial : ℤ) * a < (n.factorial + 1) * (a - n * n) := by nlinarith
      calc (n.factorial : ℤ) * a ^ (n + 1) = (n.factorial * a) * a ^ n := by ring
        _ < ((n.factorial + 1) * (a - n * n)) * a ^ n := mul_lt_mul_of_pos_right this hapos
        _ = _ := by ring
    have h3 : (n.factorial : ℤ) * (a + n) ^ n * (a - n * n)
        < (n.factorial + 1) * a ^ n * (a - n * n) := by
      calc _ ≤ _ := h1
        _ < _ := h2
        _ = _ := by ring
    have h4 : (n.factorial : ℤ) * (a + n) ^ n < (n.factorial + 1) * a ^ n :=
      lt_of_mul_lt_mul_right h3 hpos.le
    have : ((n.factorial * r ^ n : ℕ) : ℤ) < (((n.factorial + 1) * a ^ n : ℕ) : ℤ) := by
      push_cast; rw [hr]; push_cast; exact h4
    exact_mod_cast this
  symm
  apply Nat.div_eq_of_lt_le
  · rw [← hdesc]; exact hup
  · have : n.factorial * r ^ n < n.factorial * ((n.factorial + 1) * r.choose n) := by
      calc n.factorial * r ^ n < (n.factorial + 1) * a ^ n := hmain
        _ ≤ (n.factorial + 1) * r.descFactorial n := Nat.mul_le_mul_left _ hlow
        _ = n.factorial * ((n.factorial + 1) * r.choose n) := by rw [hdesc]; ring
    exact Nat.lt_of_mul_lt_mul_left this

/-- The product `∏_{y < X} (1 + (y+1) T)`. -/
def prodF (T X : ℕ) : ℕ := ∏ y ∈ range X, (1 + (y + 1) * T)

theorem prodF_le (T X : ℕ) : prodF T X ≤ (1 + X * T) ^ X := by
  unfold prodF
  calc ∏ y ∈ range X, (1 + (y + 1) * T) ≤ (1 + X * T) ^ (range X).card := by
        apply Finset.prod_le_pow_card
        intro y hy
        simp only [mem_range] at hy
        have : (y + 1) * T ≤ X * T := Nat.mul_le_mul_right _ (by omega)
        omega
    _ = _ := by simp

/-- For `T ≥ 1`, `N = T (1 + X T)^X + 1` and `T q ≡ 1 (mod N)`, the product equals
`(T^X X! C(q + X, X)) mod N`. -/
theorem prodF_eq (T X q : ℕ) (hT : 1 ≤ T) (hq : T * q % (T * (1 + X * T) ^ X + 1) = 1) :
    prodF T X = (T ^ X * X.factorial * (q + X).choose X) % (T * (1 + X * T) ^ X + 1) := by
  set N := T * (1 + X * T) ^ X + 1 with hN
  have hlt : prodF T X < N := by
    have := prodF_le T X
    have : (1 + X * T) ^ X ≤ T * (1 + X * T) ^ X := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hq' : ((T : ZMod N) * q) = 1 := by
    have h1 : (T * q : ℕ) ≡ 1 [MOD N] := by
      unfold Nat.ModEq; rw [hq]; rw [Nat.mod_eq_of_lt]
      have : 0 < (1 + X * T) ^ X := by positivity
      have : 1 ≤ T * (1 + X * T) ^ X := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
    push_cast at this; exact this
  have hasc : T ^ X * X.factorial * (q + X).choose X = ∏ y ∈ range X, (T * (q + 1 + y)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, card_range, mul_assoc,
      ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  rw [hasc, ← Nat.mod_eq_of_lt hlt]
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  unfold prodF
  push_cast
  refine Finset.prod_congr rfl fun y _ => ?_
  calc (1 + ((y : ZMod N) + 1) * T) = T * q + (y + 1) * T := by rw [hq']
    _ = T * (q + 1 + y) := by ring

end DPRM
