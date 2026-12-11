import Proof.Complete

/-!
# Size of the certificates
-/

namespace Proof

open Problem Turing.MultiTapeTM

theorem cert_length (D : ℕ) (b : List ℤ) :
    (encCert (D, b)).length =
      2 * D.size + 1 + (b.map fun a => 2 * (a.natAbs.size + 1) + 1).sum := by
  simp only [encCert, length_encPair, length_encList, length_encIntBin]
  rw [encNat_apply, Nat.size_eq_bits_len]

theorem cert_length_le {n : ℕ} (D : ℕ) (P : Fin n → ℤ) (G : ℕ) (hD : D < 2 ^ G)
    (hP : ∀ i, (P i).natAbs < 2 ^ G) :
    (encCert (D, List.ofFn P)).length ≤ (n + 1) * (2 * G + 3) := by
  rw [cert_length]
  have h1 : D.size ≤ G := Nat.size_le.2 hD
  have h2 : ((List.ofFn P).map fun a => 2 * (a.natAbs.size + 1) + 1).sum ≤ n * (2 * G + 3) := by
    rw [List.map_ofFn, List.sum_ofFn]
    calc ∑ i : Fin n, ((fun a : ℤ => 2 * (a.natAbs.size + 1) + 1) ∘ P) i
        ≤ ∑ _i : Fin n, (2 * G + 3) := Finset.sum_le_sum fun i _ => by
          have := Nat.size_le.2 (hP i)
          simp only [Function.comp_apply]
          omega
      _ = n * (2 * G + 3) := by simp
  nlinarith

/-! ### Sizes of the numbers of an instance -/

theorem sum_ratSize_le_vecSize (v : List ℚ) : (v.map ratSize).sum ≤ vecSize v := by
  unfold vecSize
  induction v with
  | nil => simp
  | cons a v ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem length_le_vecSize (v : List ℚ) : v.length ≤ vecSize v := by
  unfold vecSize
  induction v with
  | nil => simp
  | cons a v ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem sum_ratSize_flatten_le (S : List (List ℚ)) :
    (S.flatten.map ratSize).sum ≤ vecListSize S := by
  unfold vecListSize
  induction S with
  | nil => simp
  | cons v S ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih ⊢
    have := sum_ratSize_le_vecSize v
    omega

theorem sum_ratSize_allQ (I : Instance) : ((allQ I).map ratSize).sum ≤ size I := by
  unfold allQ size
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.flatten_append]
  have h1 := sum_ratSize_le_vecSize I.x
  have h2 := sum_ratSize_flatten_le I.Spos
  have h3 := sum_ratSize_flatten_le I.Sneg
  omega

theorem dim_le_size (I : Instance) : I.x.length ≤ size I := by
  have := length_le_vecSize I.x
  unfold size
  omega

theorem prod_le_two_pow (l : List ℕ) : l.prod ≤ 2 ^ (l.map Nat.size).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self a).le ih

theorem Lof_le (I : Instance) : Lof I ≤ 2 ^ size I := by
  unfold Lof
  refine (prod_le_two_pow _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  refine le_trans ?_ (sum_ratSize_allQ I)
  rw [List.map_map]
  refine List.sum_le_sum fun q _ => ?_
  simp only [Function.comp_apply, ratSize]
  omega

theorem natAbs_num_le {I : Instance} {q : ℚ} (hq : q ∈ allQ I) :
    q.num.natAbs ≤ 2 ^ size I := by
  have h1 : ratSize q ≤ ((allQ I).map ratSize).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨q, hq, rfl⟩)
  have h2 := sum_ratSize_allQ I
  have h3 : q.num.natAbs.size ≤ size I := by
    simp only [ratSize, intSize] at h1
    omega
  exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by norm_num) h3)

theorem abs_cl_le {L : ℕ} {q : ℚ} (h : intOK L q = true) : |cl L q| ≤ L * q.num.natAbs := by
  have h1 : ((cl L q : ℤ) : ℚ) = L * q := cl_eq h
  have h2 : |q| ≤ (q.num.natAbs : ℚ) := by
    have hq : q * q.den = q.num := Rat.mul_den_eq_num q
    have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
    have : |q| * q.den = (q.num.natAbs : ℚ) := by
      rw [← abs_of_pos (show (0 : ℚ) < q.den by positivity), ← abs_mul, hq, Nat.cast_natAbs,
        Int.cast_abs]
    nlinarith [abs_nonneg q]
  have h3 : |((cl L q : ℤ) : ℚ)| ≤ ((L * q.num.natAbs : ℕ) : ℚ) := by
    rw [h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have h4 : ((|cl L q| : ℤ) : ℚ) ≤ ((L * q.num.natAbs : ℕ) : ℚ) := by
    rw [Int.cast_abs]; exact h3
  have h5 : ((|cl L q| : ℤ) : ℚ) ≤ (((L * q.num.natAbs : ℕ) : ℤ) : ℚ) := by
    rw [Int.cast_natCast]; exact h4
  exact Int.cast_le.1 h5

theorem abs_Xof_le (I : Instance) (r : Fin (refs I).length) (i : Fin I.x.length) :
    |Xof I r i| ≤ 2 ^ (2 * size I) := by
  unfold Xof
  rcases List.getD_mem_or ((refs I).get r) i 0 with h | h
  · have hq := mem_allQ_of_refs (List.get_mem _ _) h
    refine (abs_cl_le (intOK_Lof hq)).trans ?_
    have := Nat.mul_le_mul (Lof_le I) (natAbs_num_le hq)
    rw [← pow_add, ← two_mul] at this
    exact_mod_cast this
  · rw [h]
    simp [cl]

theorem abs_Λof_le (I : Instance) : |Λof I| ≤ 2 ^ (2 * size I) := by
  have hq : I.ell ∈ allQ I := by simp [allQ]
  refine (abs_cl_le (intOK_Lof hq)).trans ?_
  have := Nat.mul_le_mul (Lof_le I) (natAbs_num_le hq)
  rw [← pow_add, ← two_mul] at this
  exact_mod_cast this

theorem Bof_le (I : Instance) :
    Bof I ≤ ((refs I).length * I.x.length + 1) * 2 ^ (2 * size I) := by
  unfold Bof
  have h1 : ∑ r, ∑ i, |Xof I r i| ≤
      (((refs I).length * I.x.length * 2 ^ (2 * size I) : ℕ) : ℤ) := by
    calc ∑ r, ∑ i, |Xof I r i| ≤ ∑ _r : Fin (refs I).length, ∑ _i : Fin I.x.length,
          (2 : ℤ) ^ (2 * size I) :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun i _ => abs_Xof_le I r i
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring
  have h2 : (∑ r, ∑ i, |Xof I r i|).toNat ≤ (refs I).length * I.x.length * 2 ^ (2 * size I) :=
    Int.toNat_le.2 h1
  have h3 : (Λof I).natAbs ≤ 2 ^ (2 * size I) := by
    have := abs_Λof_le I
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  nlinarith

/-! ### The bound of the linear program -/

theorem bnd_le (n R B β : ℕ) (hB : B ≤ 2 ^ β) :
    LP.bnd n R B ≤ 2 ^ ((2 * (n + 1) + (R * n + (R * R + 2))) * (2 * (n + 1) + (R * n + (R * R + 2)))
      + (2 * (n + 1) + (R * n + (R * R + 2))) * ((R * n + (R * R + 2)) + 2 * β + 7)) := by
  unfold LP.bnd
  set M := R * n + (R * R + 2)
  set Q := 2 * (n + 1) + M
  rw [show 2 ^ (Q * Q + Q * (M + 2 * β + 7)) = 2 ^ (Q * Q) * 2 ^ (Q * (M + 2 * β + 7)) from
    pow_add _ _ _]
  apply Nat.mul_le_mul
  · calc Q.factorial ≤ Q ^ Q := Nat.factorial_le_pow Q
      _ ≤ (2 ^ Q) ^ Q := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ (Q * Q) := by rw [← pow_mul]
  · rw [mul_comm Q, pow_mul]
    apply Nat.pow_le_pow_left
    have h1 : 2 * B + 2 + 1 ≤ 2 ^ (β + 3) := by
      have : 1 ≤ 2 ^ β := Nat.one_le_two_pow
      rw [pow_add]
      omega
    have h2 : (2 * B + 2 + 1) ^ 2 ≤ 2 ^ (2 * β + 6) := by
      calc (2 * B + 2 + 1) ^ 2 ≤ (2 ^ (β + 3)) ^ 2 := Nat.pow_le_pow_left h1 _
        _ = 2 ^ (2 * β + 6) := by rw [← pow_mul]; ring_nf
    have h3 : M ≤ 2 ^ M := (Nat.lt_two_pow_self).le
    have h4 : M * (2 * B + 2 + 1) ^ 2 ≤ 2 ^ (M + (2 * β + 6)) := by
      rw [pow_add]; exact Nat.mul_le_mul h3 h2
    have h5 : 1 ≤ 2 ^ (M + (2 * β + 6)) := Nat.one_le_two_pow
    calc M * (2 * B + 2 + 1) ^ 2 + 1 ≤ 2 * 2 ^ (M + (2 * β + 6)) := by omega
      _ = 2 ^ (M + 2 * β + 7) := by rw [← pow_succ']; ring_nf

end Proof
