import Mathlib
import Proof.Dioph.Binom

/-! # Diophantine functions: binomial coefficients, factorials, products -/

open Dioph Vector3 Fin2 Function

namespace DPRM

variable {α : Type}

theorem DiophFn.congr {f g : (α → ℕ) → ℕ} (d : DiophFn f) (h : ∀ v, f v = g v) : DiophFn g :=
  (funext h : f = g) ▸ d

theorem choose_dioph {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => (f v).choose (g v) := by
  have h2 := pow_dioph (const_dioph 2) df
  have h : DiophFn fun v => ((2 ^ f v + 2) ^ f v / (2 ^ f v + 1) ^ g v) % (2 ^ f v + 1) :=
    mod_dioph (div_dioph (pow_dioph (add_dioph h2 (const_dioph 2)) df)
      (pow_dioph (add_dioph h2 (const_dioph 1)) dg)) (add_dioph h2 (const_dioph 1))
  exact DiophFn.congr h fun v => (choose_eq (f v) (g v)).symm

theorem factorial_dioph {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v => (f v).factorial := by
  have hr : DiophFn fun v => (f v + 1) ^ (f v + 2) + f v :=
    add_dioph (pow_dioph (add_dioph df (const_dioph 1)) (add_dioph df (const_dioph 2))) df
  have h : DiophFn fun v => ((f v + 1) ^ (f v + 2) + f v) ^ f v /
      ((f v + 1) ^ (f v + 2) + f v).choose (f v) :=
    div_dioph (pow_dioph hr df) (choose_dioph hr df)
  exact DiophFn.congr h fun v => (factorial_eq (f v)).symm

theorem descFactorial_dioph {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => (f v).descFactorial (g v) := by
  have h : DiophFn fun v => (g v).factorial * (f v).choose (g v) :=
    mul_dioph (factorial_dioph dg) (choose_dioph df dg)
  exact DiophFn.congr h fun v => (Nat.descFactorial_eq_factorial_mul_choose _ _).symm

theorem prodF_dioph_vec : DiophFn fun v : Vector3 ℕ 2 => prodF (v &0) (v &1) := by
  have : Dioph {v : Vector3 ℕ 3 | (v &1 = 0 ∧ v &0 = 1) ∨ (1 ≤ v &1 ∧ ∃ q : ℕ,
      (v &1 * q) % (v &1 * (1 + v &2 * v &1) ^ (v &2) + 1) = 1 ∧
      v &0 = (v &1 ^ (v &2) * (v &2).factorial * (q + v &2).choose (v &2)) %
        (v &1 * (1 + v &2 * v &1) ^ (v &2) + 1))} := by
    have hN : DiophFn fun v : Vector3 ℕ 4 => v &2 * (1 + v &3 * v &2) ^ (v &3) + 1 :=
      D&2 D* (pow_dioph (D.1 D+ D&3 D* D&2) (D&3)) D+ D.1
    have hS : Dioph {w : Vector3 ℕ 4 |
        (w &2 * w &0) % (w &2 * (1 + w &3 * w &2) ^ (w &3) + 1) = 1 ∧
        w &1 = (w &2 ^ (w &3) * (w &3).factorial * (w &0 + w &3).choose (w &3)) %
          (w &2 * (1 + w &3 * w &2) ^ (w &3) + 1)} :=
      Dioph.ext ((mod_dioph (D&2 D* D&0) hN D= D.1) D∧
        (D&1 D= mod_dioph (pow_dioph (D&2) (D&3) D* factorial_dioph (D&3) D*
          choose_dioph (D&0 D+ D&3) (D&3)) hN)) fun w => Iff.rfl
    exact Dioph.ext ((D&1 D= D.0 D∧ D&0 D= D.1) D∨ (D.1 D≤ D&1 D∧ (D∃) 3 hS)) fun v => Iff.rfl
  refine (diophFn_vec _).2 (Dioph.ext this fun v => ?_)
  show _ ↔ prodF (v &1) (v &2) = v &0
  constructor
  · rintro (⟨h1, h0⟩ | ⟨hT, q, hq, hz⟩)
    · rw [h1, h0]; simp [prodF]
    · rw [hz]; exact prodF_eq _ _ _ hT hq
  · intro h
    rcases Nat.eq_zero_or_pos (v &1) with h1 | hT
    · left; refine ⟨h1, ?_⟩; rw [← h, h1]; simp [prodF]
    · right
      refine ⟨hT, ?_⟩
      set T := v &1
      set X := v &2
      set N := T * (1 + X * T) ^ X + 1
      have hN1 : 1 < N := by
        have : 0 < (1 + X * T) ^ X := by positivity
        have : 0 < T * (1 + X * T) ^ X := by positivity
        omega
      have hcop : Nat.Coprime T N := by
        show Nat.gcd T (T * (1 + X * T) ^ X + 1) = 1
        rw [Nat.gcd_comm, Nat.gcd_mul_left_add_left]
        simp
      have : NeZero N := ⟨by omega⟩
      let u := ZMod.unitOfCoprime T hcop
      refine ⟨(u⁻¹ : (ZMod N)ˣ).val.val, ?_, ?_⟩
      · have : ((T * (u⁻¹ : (ZMod N)ˣ).val.val : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          have : (T : ZMod N) = (u : ZMod N) := rfl
          rw [this, Units.mul_inv]
        have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp this
        rw [this, Nat.mod_eq_of_lt hN1]
      · rw [← h]
        apply prodF_eq _ _ _ hT
        have : ((T * (u⁻¹ : (ZMod N)ˣ).val.val : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          have : (T : ZMod N) = (u : ZMod N) := rfl
          rw [this, Units.mul_inv]
        have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp this
        rw [this, Nat.mod_eq_of_lt hN1]

theorem prodF_dioph {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => prodF (f v) (g v) :=
  diophFn_comp2 df dg prodF_dioph_vec

end DPRM
