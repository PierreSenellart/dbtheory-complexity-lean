import Proof.AvgMath
import Proof.Build
import Proof.Decode
import Proof.Oracle
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial

/-!
# Common facts for both reductions: the counted number, bit reading, size bounds
-/

namespace Proof

open Problem Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem count_inst (p : Param) (c : Cfg) (A : List (List Bool)) :
    count p (inst c A) = encodeRat (shapley p (inst c A).endo (inst c A).exo (inst c A).fact) := by
  unfold count; rw [if_pos (inst_valid c A)]

theorem ofBits_ofFn_testBit (c B : ℕ) (h : c < 2 ^ B) :
    ofBits (List.ofFn fun i : Fin B => c.testBit i) = c := by
  have : (List.ofFn fun i : Fin B => c.testBit i) = Cslib.BitString.lowBits B c := by
    refine List.ext_getElem (by simp [Cslib.BitString.lowBits]) fun i h₁ h₂ => ?_
    simp [Cslib.BitString.lowBits]
  rw [this, ofBits_lowBits h]

theorem encode_int_le (z : ℤ) : Encodable.encode z ≤ 2 * z.natAbs + 1 := by
  cases z with
  | ofNat n => rw [encode_ofNat]; simp
  | negSucc n => rw [encode_negSucc]; simp [Int.natAbs_negSucc]

theorem encodeRat_lt (v : ℚ) (k : ℕ) (hnum : v.num.natAbs < 2 ^ k) (hden : v.den < 2 ^ k) :
    encodeRat v < 2 ^ (2 * k + 2) := by
  unfold encodeRat
  have h1 := encode_int_le v.num
  have h2 : Encodable.encode v.num < 2 ^ (k + 1) := by rw [pow_succ]; omega
  have h3 : v.den < 2 ^ (k + 1) := by rw [pow_succ]; omega
  calc Nat.pair (Encodable.encode v.num) v.den
      < (max (Encodable.encode v.num) v.den + 1) ^ 2 := Nat.pair_lt_max_add_one_sq _ _
    _ ≤ (2 ^ (k + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 2 ^ (2 * k + 2) := by rw [← pow_mul]; ring_nf

/-- A nonnegative rational `N / D` has numerator at most `N` and denominator at most `D`. -/
theorem num_den_le (N D : ℕ) (hD : 0 < D) :
    ((N : ℚ) / D).num.natAbs ≤ N ∧ ((N : ℚ) / D).den ≤ D := by
  have hv : (N : ℚ) / D = Rat.divInt N D := by rw [Rat.divInt_eq_div]; push_cast; rfl
  rw [hv]
  constructor
  · rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp
    · have := Rat.num_dvd (N : ℤ) (b := (D : ℤ)) (by exact_mod_cast hD.ne')
      have := Int.natAbs_le_of_dvd_ne_zero this (by exact_mod_cast hpos.ne')
      simpa using this
  · have := Rat.den_dvd (N : ℤ) (D : ℤ)
    have := Int.le_of_dvd (by exact_mod_cast hD) this
    exact_mod_cast this

theorem factorial_le_two_pow (k : ℕ) : k.factorial ≤ 2 ^ (k * k) := by
  calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
    _ ≤ (2 ^ k) ^ k := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le k
    _ = 2 ^ (k * k) := by rw [← pow_mul]

theorem edgesL_nodup (A : List (List Bool)) : (edgesL A).Nodup := by
  unfold edgesL
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · exact ((List.nodup_range).filter _).map (fun a b h => by simpa using h)
  · refine (List.nodup_range).pairwise_of_forall_ne fun i _ j _ hij => ?_
    rw [Function.onFun, List.disjoint_left]
    intro e he he'
    simp only [List.mem_map] at he he'
    obtain ⟨_, _, rfl⟩ := he
    obtain ⟨_, _, h⟩ := he'
    simp only [Prod.mk.injEq] at h
    exact hij h.1.symm

theorem card_edgesF (A : List (List Bool)) : (edgesF A).card = (edgesL A).length :=
  List.toFinset_card_of_nodup (edgesL_nodup A)

theorem card_edgesF_le (A : List (List Bool)) : (edgesF A).card ≤ A.length * A.length := by
  calc (edgesF A).card ≤ (Finset.range A.length ×ˢ Finset.range A.length).card :=
        Finset.card_le_card fun e he => by
          have := mem_edgesF.1 he
          simp [this.1, this.2.1]
    _ = A.length * A.length := by simp

theorem perm_le (A : List (List Bool)) :
    Cslib.Complexity.ZeroOnePermanent A ≤ 2 ^ (edgesF A).card := by
  rw [zeroOnePermanent_eq_card]
  calc _ ≤ (edgesF A).powerset.card := Finset.card_filter_le _ _
    _ = _ := Finset.card_powerset _

theorem wt_pos (m n : ℕ) : 0 < wt m n := by
  unfold wt; positivity

namespace PT

variable {γ : Type} {encγ : γ ↪ List Bool}

theorem numEdges {A : γ → List (List Bool)} (hA : ComputableInPolyTime A encγ encTable) :
    ComputableInPolyTime (fun x => (edgesF (A x)).card) encγ encUnary := by
  have h := (length_list encEdge).comp (edgesL hA)
  exact h.of_enc_eq fun x => by simp [card_edgesF]

theorem lenT {A : γ → List (List Bool)} (hA : ComputableInPolyTime A encγ encTable) :
    ComputableInPolyTime (fun x => (A x).length) encγ encUnary :=
  (length_list _).comp hA

/-- `1 / wt m n`, computed from `m` and `n` in unary. -/
theorem invWt {m n : γ → ℕ} (hm : ComputableInPolyTime m encγ encUnary)
    (hn : ComputableInPolyTime n encγ encUnary) :
    ComputableInPolyTime (fun x => ((m x + 1).factorial : ℚ) /
      (((n x).factorial * (m x - n x).factorial : ℕ) : ℚ)) encγ encRat := by
  have h1 := natRat.comp (binary_factorial.comp (unary_add' hm (const 1)))
  have h2 := natRat.comp (binary_mul' (binary_factorial.comp hn)
    (binary_factorial.comp (unary_sub' hm hn)))
  have h := rat_div' h1 h2
  exact h

end PT

end Proof
