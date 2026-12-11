import Mathlib

/-!
# Bit vectors, incrementation and comparison chains

Numbers below `2 ^ m` are written as `m` bits, least significant first (`bitsL`). Adding one is
computed bit by bit with a carry (`carry`), and comparing with a constant with a running flag
(`gtb`).
-/

namespace Proof

/-- Bit `i` of `A`, as `0` or `1`. -/
def bit (A i : ℕ) : ℕ := A / 2 ^ i % 2

/-- The `m` low bits of `A`, least significant first. -/
def bitsL (m A : ℕ) : List ℕ := (List.range m).map (bit A)

theorem bit_le_one (A i : ℕ) : bit A i ≤ 1 := by
  unfold bit; omega

theorem length_bitsL (m A : ℕ) : (bitsL m A).length = m := by simp [bitsL]

theorem bit_zero_left (i : ℕ) : bit 0 i = 0 := by simp [bit]

theorem bit_of_lt {A i : ℕ} (h : A < 2 ^ i) : bit A i = 0 := by
  simp [bit, Nat.div_eq_of_lt h]

theorem testBit_eq_bit (A i : ℕ) : A.testBit i = decide (bit A i = 1) :=
  Nat.testBit_eq_decide_div_mod_eq

theorem eq_of_bit_eq {m A B : ℕ} (hA : A < 2 ^ m) (hB : B < 2 ^ m)
    (h : ∀ i < m, bit A i = bit B i) : A = B := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_eq_bit, testBit_eq_bit]
  by_cases hi : i < m
  · rw [h i hi]
  · have h1 : A < 2 ^ i := lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : B < 2 ^ i := lt_of_lt_of_le hB (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [bit_of_lt h1, bit_of_lt h2]

theorem bitsL_inj {m A B : ℕ} (hA : A < 2 ^ m) (hB : B < 2 ^ m) (h : bitsL m A = bitsL m B) :
    A = B := by
  apply eq_of_bit_eq hA hB
  intro i hi
  have := congrArg (fun l => l[i]?) h
  simpa [bitsL, List.getElem?_map, hi] using this

theorem bit_mod {A m i : ℕ} (hi : i < m) : bit (A % 2 ^ m) i = bit A i := by
  unfold bit
  have : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← pow_add]; congr 1; omega
  rw [this, Nat.mod_mul_right_div_self]
  have h2 : 2 ^ (m - i) = 2 * 2 ^ (m - i - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [h2, Nat.mod_mul_right_mod]

theorem mod_pow_succ' (A i : ℕ) : A % 2 ^ (i + 1) = A % 2 ^ i + 2 ^ i * bit A i :=
  Nat.mod_pow_succ

theorem mod_two_pow_lt (A i : ℕ) : A % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)

/-! ### Incrementation -/

/-- The carry into bit `i` when adding one to `A`. -/
def carry (A i : ℕ) : ℕ := if A % 2 ^ i + 1 = 2 ^ i then 1 else 0

theorem carry_zero (A : ℕ) : carry A 0 = 1 := by simp [carry, Nat.mod_one]

theorem carry_le_one (A i : ℕ) : carry A i ≤ 1 := by unfold carry; split_ifs <;> omega

theorem div_succ_eq (A i : ℕ) : (A + 1) / 2 ^ i = A / 2 ^ i + carry A i := by
  have hP : 0 < 2 ^ i := by positivity
  have hX := mod_two_pow_lt A i
  have hd := Nat.div_add_mod A (2 ^ i)
  unfold carry
  split_ifs with h
  · have : A + 1 = 2 ^ i * (A / 2 ^ i + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.mul_div_cancel_left _ hP]
  · have : A + 1 = (A % 2 ^ i + 1) + 2 ^ i * (A / 2 ^ i) := by omega
    rw [this, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (by omega)]
    omega

/-- The output bit of the incrementation. -/
theorem inc_out (A i : ℕ) : (bit A i + carry A i) % 2 = bit (A + 1) i := by
  have h := div_succ_eq A i
  unfold bit
  rw [h]
  have := carry_le_one A i
  omega

/-- The carry out of bit `i`. -/
theorem inc_carry (A i : ℕ) : (bit A i + carry A i) / 2 = carry A (i + 1) := by
  have hX := mod_two_pow_lt A i
  have hb := bit_le_one A i
  have hs := mod_pow_succ' A i
  have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
  unfold carry
  rw [hs, hpow]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h | h <;> rw [h] <;> split_ifs <;> omega

theorem carry_top {A m : ℕ} (hA : A < 2 ^ m) : carry A m = if A + 1 = 2 ^ m then 1 else 0 := by
  simp [carry, Nat.mod_eq_of_lt hA]

/-- The rows of incrementation: input bit, carry in, output bit, carry out. -/
def incRow (a c : ℕ) : List ℕ := [a, c, (a + c) % 2, (a + c) / 2]

/-- A chain of incrementation rows with carry `1` into bit `0` computes the bits of `A + 1` and
its carries. -/
theorem inc_chain {m A : ℕ} {fa fc fo : ℕ → ℕ} (hc0 : fc 0 = 1)
    (ha : ∀ i < m, fa i = bit A i)
    (hrow : ∀ i < m, ∃ a ≤ 1, ∃ c ≤ 1, [fa i, fc i, fo i, fc (i + 1)] = incRow a c) :
    (∀ i ≤ m, fc i = carry A i) ∧ ∀ i < m, fo i = bit (A + 1) i := by
  have hcar : ∀ i ≤ m, fc i = carry A i := by
    intro i hi
    induction i with
    | zero => rw [hc0, carry_zero]
    | succ i ih =>
      obtain ⟨a, -, c, -, hr⟩ := hrow i (by omega)
      simp only [incRow, List.cons.injEq, and_true] at hr
      obtain ⟨h1, h2, -, h4⟩ := hr
      rw [h4, ← h1, ← h2, ha i (by omega), ih (by omega), inc_carry]
  refine ⟨hcar, fun i hi => ?_⟩
  obtain ⟨a, -, c, -, hr⟩ := hrow i hi
  simp only [incRow, List.cons.injEq, and_true] at hr
  obtain ⟨h1, h2, h3, -⟩ := hr
  rw [h3, ← h1, ← h2, ha i hi, hcar i hi.le, inc_out]

/-! ### Comparison with a constant -/

/-- Whether the `i` low bits of `Z` exceed those of `K`, as `0` or `1`. -/
def gtb (Z K i : ℕ) : ℕ := if K % 2 ^ i < Z % 2 ^ i then 1 else 0

/-- The comparison flag after a bit: the higher bit decides, ties keep the flag. -/
def gtRow (z kk g : ℕ) : ℕ := if kk < z then 1 else if z < kk then 0 else g

theorem gtb_zero (Z K : ℕ) : gtb Z K 0 = 0 := by simp [gtb, Nat.mod_one]

theorem gtb_le_one (Z K i : ℕ) : gtb Z K i ≤ 1 := by unfold gtb; split_ifs <;> omega

theorem gtb_succ (Z K i : ℕ) : gtb Z K (i + 1) = gtRow (bit Z i) (bit K i) (gtb Z K i) := by
  have hZ := mod_two_pow_lt Z i
  have hK := mod_two_pow_lt K i
  have hz := bit_le_one Z i
  have hk := bit_le_one K i
  unfold gtb gtRow
  rw [mod_pow_succ' Z i, mod_pow_succ' K i]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz with h | h <;> rw [h] <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with h' | h' <;> rw [h'] <;>
    split_ifs <;> omega

theorem gtb_top {Z K m : ℕ} (hZ : Z < 2 ^ m) (hK : K < 2 ^ m) :
    gtb Z K m = if K < Z then 1 else 0 := by
  simp [gtb, Nat.mod_eq_of_lt hZ, Nat.mod_eq_of_lt hK]

/-- A comparison chain starting from `0`. -/
theorem gt_chain {m Z K : ℕ} {fz fg : ℕ → ℕ} (hg0 : fg 0 = 0)
    (hz : ∀ i < m, fz i = bit Z i)
    (hrow : ∀ i < m, fg (i + 1) = gtRow (fz i) (bit K i) (fg i)) :
    ∀ i ≤ m, fg i = gtb Z K i := by
  intro i hi
  induction i with
  | zero => rw [hg0, gtb_zero]
  | succ i ih => rw [hrow i (by omega), ih (by omega), hz i (by omega), gtb_succ]

/-! ### Numbers from bits -/

/-- The number with the bits `f 0, …, f (m - 1)`. -/
def ofBits (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => ofBits f m + 2 ^ m * f m

theorem ofBits_lt {f : ℕ → ℕ} (hf : ∀ i, f i ≤ 1) (m : ℕ) : ofBits f m < 2 ^ m := by
  induction m with
  | zero => simp [ofBits]
  | succ m ih =>
    simp only [ofBits, pow_succ]
    have := hf m
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h <;> rw [h] <;> omega

theorem bit_ofBits {f : ℕ → ℕ} (hf : ∀ i, f i ≤ 1) (m : ℕ) : ∀ i < m, bit (ofBits f m) i = f i := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    have hlt := ofBits_lt hf m
    simp only [ofBits]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [← ih i hi]
      unfold bit
      have : 2 ^ m * f m = 2 ^ i * (2 * (2 ^ (m - i - 1) * f m)) := by
        have h2 : 2 ^ m = 2 ^ i * 2 * 2 ^ (m - i - 1) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        rw [h2]; ring
      rw [this, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    · unfold bit
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
      have := hf i
      omega

end Proof
