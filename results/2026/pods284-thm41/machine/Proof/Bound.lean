import Proof.Param
import Proof.Solve

/-! The values of the counting function on the gadget instances have polynomially many bits. -/

namespace Proof

open Problem Finset Polynomial

lemma pair_lt (a b : ℕ) : Nat.pair a b < (a + b + 1) ^ 2 := by
  unfold Nat.pair
  split_ifs <;> nlinarith

lemma encodeRat_lt_of_frac (q : ℚ) (z K M : ℕ) (hK : 0 < K) (hq : q = (z : ℚ) / (K : ℚ))
    (hz : z ≤ M) : encodeRat q < (2 * M + K + 1) ^ 2 := by
  have hq' : q = Rat.divInt (z : ℤ) (K : ℤ) := by rw [hq, Rat.divInt_eq_div]; push_cast; rfl
  have hnum : q.num.natAbs ≤ z := by
    rcases Nat.eq_zero_or_pos z with rfl | hz0
    · simp [hq]
    · have := Rat.num_dvd (z : ℤ) (b := (K : ℤ)) (by exact_mod_cast hK.ne')
      rw [← hq'] at this
      have := Int.natAbs_dvd_natAbs.2 this
      simpa using Nat.le_of_dvd hz0 this
  have hden : q.den ≤ K := by
    have := Rat.den_dvd (z : ℤ) (K : ℤ)
    rw [← hq'] at this
    exact Nat.le_of_dvd hK (by exact_mod_cast this)
  have hnn : 0 ≤ q := by rw [hq]; positivity
  have henc : encodeInt q.num ≤ 2 * z := by
    have h0 : 0 ≤ q.num := Rat.num_nonneg.2 hnn
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hn] at hnum ⊢
    simp only [encodeInt] at hnum ⊢
    simp at hnum
    omega
  unfold encodeRat
  calc Nat.pair (encodeInt q.num) q.den < (encodeInt q.num + q.den + 1) ^ 2 := pair_lt _ _
    _ ≤ (2 * M + K + 1) ^ 2 := by
      apply Nat.pow_le_pow_left; omega

lemma factorial_le_two_pow (n : ℕ) : n.factorial ≤ 2 ^ (n ^ 2) := by
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
    _ = 2 ^ (n ^ 2) := by rw [← pow_mul, sq]

/-- The number of bits read per value. -/
def Lbits (A : List (List Bool)) : ℕ := 2 * (2 * Dval A + 2 + (2 * Dval A + 1) ^ 2)

lemma card_B (A : List (List Bool)) {Q : CQ} (W : Witness Q) (hQ : Q.SelfJoinFree) :
    (Uset A W ∪ Wset A W).card = Dval A := by
  rw [Finset.card_union_of_disjoint (disjoint_UW A W hQ)]
  have hU : (Uset A W).card = 2 * A.length * reps A := by
    unfold Uset
    rw [List.toFinset_card_of_nodup]
    · simp [vcopies, List.length_flatMap, List.sum_replicate]
    · refine List.Nodup.map (fun a a' h => (fact1_inj W).1 h) ?_
      unfold vcopies
      rw [List.nodup_flatMap]
      refine ⟨fun v _ => List.nodup_range.map fun c c' h => (Nat.pair_eq_pair.1 h).2, ?_⟩
      refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro v v' _ _ hne
      rw [Function.onFun, List.disjoint_left]
      intro a ha ha'
      simp only [List.mem_map] at ha ha'
      obtain ⟨c, -, rfl⟩ := ha
      obtain ⟨c', -, h⟩ := ha'
      exact hne (Nat.pair_eq_pair.1 h).1.symm
  have hW : (Wset A W).card = (elist A).length := by
    rw [Wset_eq, Finset.card_image_of_injective _ (edgeFact_inj W), length_elist]
  rw [hU, hW]; rfl

theorem count_lt (c : Case) (W : Witness c.1.query) (A : List (List Bool)) (m : ℕ)
    (hm : m ≤ Dval A) : count (paramOf c W) (inst W (rst A m)) < 2 ^ Lbits A := by
  have hQ := c.1.selfJoinFree
  set B := Uset A W ∪ Wset A W with hB
  set N := B.card + m with hN
  rw [count_inst]
  -- the fraction
  let z : ℕ := ∑ C ∈ B.powerset, if phi A W C then 0 else C.card.factorial * (N - C.card).factorial
  have hfrac : ilin (X ^ m * Ppoly A (reps A)) = (z : ℚ) / ((N + 1).factorial : ℚ) := by
    rw [← Jpoly_eq A W hQ]
    unfold Jpoly
    rw [Finset.mul_sum, map_sum]
    simp only [z, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [Finset.mem_powerset] at hC
    have hle : C.card ≤ B.card := Finset.card_le_card hC
    split_ifs with h
    · simp
    · rw [show (X : ℚ[X]) ^ m * ((1 - X) ^ C.card * X ^ (B.card - C.card)) =
          (1 - X) ^ C.card * X ^ (N - C.card) by
        rw [show N - C.card = (B.card - C.card) + m by omega, pow_add]; ring]
      rw [ilin_beta, show C.card + (N - C.card) + 1 = N + 1 by omega]
      push_cast; ring
  have hz : z ≤ 2 ^ B.card * N.factorial := by
    calc z ≤ ∑ C ∈ B.powerset, N.factorial := by
          refine Finset.sum_le_sum fun C hC => ?_
          rw [Finset.mem_powerset] at hC
          have hle : C.card ≤ N := (Finset.card_le_card hC).trans (by omega)
          split_ifs
          · exact Nat.zero_le _
          · have := Nat.factorial_mul_factorial_dvd_factorial (show C.card ≤ N from hle)
            exact Nat.le_of_dvd (Nat.factorial_pos _) (by
              have e : C.card.factorial * (N - C.card).factorial ∣ N.factorial := this
              exact e)
      _ = 2 ^ B.card * N.factorial := by rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul]
  have h1 := encodeRat_lt_of_frac _ z (N + 1).factorial (2 ^ B.card * N.factorial)
    (Nat.factorial_pos _) hfrac hz
  refine lt_of_lt_of_le h1 ?_
  have hBD : B.card = Dval A := card_B A W hQ
  have hND : N ≤ 2 * Dval A := by omega
  have hNf : N.factorial ≤ (N + 1).factorial := Nat.factorial_le (by omega)
  have hK : (N + 1).factorial ≤ 2 ^ ((2 * Dval A + 1) ^ 2) :=
    (factorial_le_two_pow _).trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.pow_le_pow_left (by omega) 2))
  have h2B : 2 ^ B.card ≤ 2 ^ (2 * Dval A) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbase : 2 * (2 ^ B.card * N.factorial) + (N + 1).factorial + 1 ≤
      2 ^ (2 * Dval A + 2 + (2 * Dval A + 1) ^ 2) := by
    have hK1 : 1 ≤ 2 ^ ((2 * Dval A + 1) ^ 2) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (2 * Dval A) := Nat.one_le_two_pow
    rw [pow_add, pow_add]
    have := Nat.mul_le_mul h2B (hNf.trans hK)
    nlinarith
  calc (2 * (2 ^ B.card * N.factorial) + (N + 1).factorial + 1) ^ 2
      ≤ (2 ^ (2 * Dval A + 2 + (2 * Dval A + 1) ^ 2)) ^ 2 := Nat.pow_le_pow_left hbase 2
    _ = 2 ^ Lbits A := by rw [← pow_mul, Lbits]; ring_nf

end Proof
