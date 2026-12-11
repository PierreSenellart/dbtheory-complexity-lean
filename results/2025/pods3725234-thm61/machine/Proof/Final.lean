import Proof.Size
import Proof.RedCorrect

/-!
# NP-completeness
-/

namespace Proof

open Problem Cslib.Complexity Turing.MultiTapeTM

/-- The constant of the certificate-size bound. -/
def C2 (K : ℕ) : ℕ :=
  2 * ((K * K + K + 2 + 2) ^ 2 + (K * K + K + 2 + 2) * (3 * (K * K + K + 2) + 7) + 1) + 3

theorem arith (K n E : ℕ) (hn : n ≤ E) :
    (n + 1) * (2 * (E + ((2 * (n + 1) + (K * n + (K * K + 2))) *
      (2 * (n + 1) + (K * n + (K * K + 2))) + (2 * (n + 1) + (K * n + (K * K + 2))) *
        ((K * n + (K * K + 2)) + 2 * (K * n + 1 + 2 * E) + 7)) + 1) + 3) ≤
      C2 K * (E + 1) ^ 3 := by
  set c := K * K + K + 2 with hc
  set e := E + 1 with he
  have he1 : 1 ≤ e := by omega
  have hne : n + 1 ≤ e := by omega
  have hM : K * n + (K * K + 2) ≤ c * e := by
    have h1 : K * n ≤ K * e := Nat.mul_le_mul_left _ (by omega)
    have h2 : K * K + 2 ≤ (K * K + 2) * e := Nat.le_mul_of_pos_right _ he1
    calc K * n + (K * K + 2) ≤ K * e + (K * K + 2) * e := by omega
      _ = (K * K + K + 2) * e := by ring
  have hQ : 2 * (n + 1) + (K * n + (K * K + 2)) ≤ (c + 2) * e := by
    have : (c + 2) * e = c * e + 2 * e := by ring
    omega
  have hβ : K * n + (K * K + 2) + 2 * (K * n + 1 + 2 * E) + 7 ≤ (3 * c + 7) * e := by
    have h1 : K * n ≤ K * e := Nat.mul_le_mul_left _ (by omega)
    have h2 : K * e ≤ c * e := Nat.mul_le_mul_right _ (by omega)
    have h3 : (3 * c + 7) * e = 3 * (c * e) + 7 * e := by ring
    omega
  have hQQ := Nat.mul_le_mul hQ hQ
  have hQβ := Nat.mul_le_mul hQ hβ
  have hG0 : (2 * (n + 1) + (K * n + (K * K + 2))) * (2 * (n + 1) + (K * n + (K * K + 2))) +
      (2 * (n + 1) + (K * n + (K * K + 2))) *
        ((K * n + (K * K + 2)) + 2 * (K * n + 1 + 2 * E) + 7) ≤
      ((c + 2) ^ 2 + (c + 2) * (3 * c + 7)) * (e * e) := by
    have : ((c + 2) ^ 2 + (c + 2) * (3 * c + 7)) * (e * e) =
        (c + 2) * e * ((c + 2) * e) + (c + 2) * e * ((3 * c + 7) * e) := by ring
    omega
  have hee : e ≤ e * e := Nat.le_mul_of_pos_left _ he1
  have hG : E + ((2 * (n + 1) + (K * n + (K * K + 2))) *
      (2 * (n + 1) + (K * n + (K * K + 2))) + (2 * (n + 1) + (K * n + (K * K + 2))) *
        ((K * n + (K * K + 2)) + 2 * (K * n + 1 + 2 * E) + 7)) + 1 ≤
      ((c + 2) ^ 2 + (c + 2) * (3 * c + 7) + 1) * (e * e) := by
    have : ((c + 2) ^ 2 + (c + 2) * (3 * c + 7) + 1) * (e * e) =
        ((c + 2) ^ 2 + (c + 2) * (3 * c + 7)) * (e * e) + e * e := by ring
    omega
  set C1 := (c + 2) ^ 2 + (c + 2) * (3 * c + 7) + 1
  have hfin : (n + 1) * (2 * (C1 * (e * e)) + 3) ≤ C2 K * e ^ 3 := by
    have h1 : (n + 1) * (2 * (C1 * (e * e)) + 3) ≤ e * (2 * (C1 * (e * e)) + 3) :=
      Nat.mul_le_mul_right _ hne
    have h2 : 3 * e ≤ 3 * (e * e * e) := by
      have := Nat.le_mul_of_pos_left (e * e) he1
      have := Nat.le_mul_of_pos_left e he1
      nlinarith
    have h3 : C2 K * e ^ 3 = 2 * C1 * (e * e * e) + 3 * (e * e * e) := by
      simp only [C2, C1, hc]; ring
    have h4 : e * (2 * (C1 * (e * e)) + 3) = 2 * C1 * (e * e * e) + 3 * e := by ring
    omega
  calc _ ≤ (n + 1) * (2 * (C1 * (e * e)) + 3) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := hfin

theorem refs_length {k : ℕ} {I : Instance} (h : WellFormed k I) (hk : Odd k) :
    (refs I).length = k + 2 := by
  obtain ⟨_, _, _, _, _, hP, hN, _⟩ := h
  simp only [refs, List.length_cons, List.length_append, hP, hN]
  have := odd_two_mul_half hk
  omega

/-- **Completeness with a size bound.** -/
theorem complete {k : ℕ} (hk : Odd k) (I : Instance) (h : IsYes ⟨k, hk⟩ I) :
    ∃ c : Cert, checkI k (I, c) = true ∧ (encCert c).length ≤ C2 (k + 2) * (size I + 1) ^ 3 := by
  have hR := refs_length h.1 hk
  obtain ⟨S, P, hS, hSb, hPb, hcheck⟩ := complete_sem hk I h
  refine ⟨_, hcheck, ?_⟩
  have hn : I.x.length ≤ size I := dim_le_size I
  have hB : Bof I ≤ 2 ^ ((k + 2) * I.x.length + 1 + 2 * size I) := by
    have h1 := Bof_le I
    rw [hR] at h1
    have h2 : (k + 2) * I.x.length + 1 ≤ 2 ^ ((k + 2) * I.x.length + 1) :=
      (Nat.lt_two_pow_self).le
    calc Bof I ≤ ((k + 2) * I.x.length + 1) * 2 ^ (2 * size I) := h1
      _ ≤ 2 ^ ((k + 2) * I.x.length + 1) * 2 ^ (2 * size I) := Nat.mul_le_mul_right _ h2
      _ = _ := by rw [← pow_add]
  have hbnd := bnd_le I.x.length (refs I).length (Bof I) _ hB
  rw [hR] at hbnd hSb hPb
  obtain ⟨G0, hG0⟩ : ∃ G0, G0 = (2 * (I.x.length + 1) + ((k + 2) * I.x.length +
      ((k + 2) * (k + 2) + 2))) * (2 * (I.x.length + 1) + ((k + 2) * I.x.length +
      ((k + 2) * (k + 2) + 2))) + (2 * (I.x.length + 1) + ((k + 2) * I.x.length +
      ((k + 2) * (k + 2) + 2))) * (((k + 2) * I.x.length + ((k + 2) * (k + 2) + 2)) +
      2 * ((k + 2) * I.x.length + 1 + 2 * size I) + 7) := ⟨_, rfl⟩
  rw [← hG0] at hbnd
  have hSle : S.toNat ≤ 2 ^ G0 := by
    have : S ≤ ((2 ^ G0 : ℕ) : ℤ) := hSb.trans (by exact_mod_cast hbnd)
    omega
  have hL : Lof I ≤ 2 ^ size I := Lof_le I
  have hD : Lof I * S.toNat < 2 ^ (size I + G0 + 1) := by
    have := Nat.mul_le_mul hL hSle
    rw [← pow_add] at this
    have h2 : 2 ^ (size I + G0) < 2 ^ (size I + G0 + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hP : ∀ i, (P i).natAbs < 2 ^ (size I + G0 + 1) := by
    intro i
    have h1 : |P i| ≤ ((2 ^ G0 : ℕ) : ℤ) := (hPb i).trans (by exact_mod_cast hbnd)
    have h2 : (P i).natAbs ≤ 2 ^ G0 := by
      rw [Int.abs_eq_natAbs] at h1
      exact_mod_cast h1
    have h3 : 2 ^ G0 < 2 ^ (size I + G0 + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  refine (cert_length_le _ P _ hD hP).trans ?_
  rw [hG0]
  exact arith (k + 2) I.x.length (size I) hn

theorem mem_NP {k : ℕ} (hk : Odd k) : {i | IsYes ⟨k, hk⟩ i} ∈ NP Spec.enc := by
  obtain ⟨c, d, hsize⟩ := Spec.size_le_enc
  refine mem_NP_of_check certDecoder
    (p := Polynomial.C (C2 (k + 2)) *
      (Polynomial.C c * (Polynomial.X + 1) ^ d + 1) ^ 3)
    (checkI_poly k) (fun a b h => sound hk a b h) ?_
  intro I hI
  obtain ⟨cert, hcheck, hlen⟩ := complete hk I hI
  refine ⟨cert, hcheck, hlen.trans ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hsize I; omega) _)

theorem npHard {k : ℕ} (hk : Odd k) : NPHard Spec.enc {i | IsYes ⟨k, hk⟩ i} := by
  refine SubsetSum_npHard.trans ⟨fun s => red k (SubsetSum.toPartition s),
    (red_poly k).comp SubsetSum.computableInPolyTime_toPartition, fun s => ?_⟩
  have hpos : 0 < (SubsetSum.toPartition s).sum := by
    simp [SubsetSum.toPartition]
  change s ∈ SubsetSum ↔ IsYes ⟨k, hk⟩ (red k (SubsetSum.toPartition s))
  rw [red_isYes_iff _ hk hpos, SubsetSum.toPartition_mem_iff]

end Proof
