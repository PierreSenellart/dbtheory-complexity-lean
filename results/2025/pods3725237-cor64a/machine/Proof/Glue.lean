import Proof.Machine.Main
import Proof.Tiling.Over

/-!
# The reduction and its correctness
-/

set_option linter.unusedSectionVars false

namespace ProofGlue

open Turing ProofTiling ProofMachine ProofCRPQ

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State] (tm : MultiTapeTM k Bool State)

/-- The width exponent for inputs of length `n`. -/
def mOf (d C n : ℕ) : ℕ := n ^ d + n + C

/-- The reduction: the instance of the minimization problem built from the input word `x`. -/
noncomputable def red (d C : ℕ) (x : List Bool) : Problem.Instance :=
  theInstance (A0 (Letter k State)) 5
    (Kre (sys tm) (mOf d C x.length) (blank tm.q₀ x) (preL tm.q₀ x))
    (Lres (sys tm) (mOf d C x.length))

theorem size_bound (d c₁ c₂ n : ℕ) :
    c₁ * 2 ^ (n ^ d) + c₂ + 2 ≤ 2 ^ (mOf d (c₁ + c₂ + 8) n - 1) ∧
      n + 6 ≤ 2 ^ (mOf d (c₁ + c₂ + 8) n - 1) := by
  have e : mOf d (c₁ + c₂ + 8) n - 1 = n ^ d + n + (c₁ + c₂ + 7) := by simp [mOf]
  rw [e, pow_add, pow_add]
  have hX : 1 ≤ 2 ^ (n ^ d) := Nat.one_le_two_pow
  have hY : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hZ : c₁ + c₂ + 8 ≤ 2 ^ (c₁ + c₂ + 7) := by
    have := Nat.lt_two_pow_self (n := c₁ + c₂ + 7); omega
  set X := 2 ^ (n ^ d)
  set Y := 2 ^ n
  set Z := 2 ^ (c₁ + c₂ + 7)
  constructor
  · have h1 : X * Z ≤ X * Y * Z := by
      apply Nat.mul_le_mul_right; exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : X * (c₁ + c₂ + 8) ≤ X * Z := Nat.mul_le_mul_left _ hZ
    nlinarith
  · have h1 : Y * Z ≤ X * Y * Z := by
      apply Nat.mul_le_mul_right; exact Nat.le_mul_of_pos_left _ (by omega)
    have h2 : Y * 8 ≤ Y * Z := Nat.mul_le_mul_left _ (by omega)
    nlinarith

theorem two_le_mOf (d c₁ c₂ n : ℕ) : 2 ≤ mOf d (c₁ + c₂ + 8) n := by simp [mOf]; omega

theorem length_preL (q₀ : State) (x : List Bool) :
    (preL q₀ x : List (Letter k State)).length = x.length + 4 := by simp [preL]

/-- **Correctness of the reduction.** -/
theorem red_correct (d c₁ c₂ : ℕ) (x : List Bool) (b : Bool) {t : ℕ}
    (hcomp : tm.ComputesInTimeAndSpace x [b] t (c₁ * 2 ^ (x.length ^ d) + c₂)) (q : Problem.Param) :
    Problem.IsYes q (red tm d (c₁ + c₂ + 8) x) ↔ b = true := by
  obtain ⟨hs1, hs2⟩ := size_bound d c₁ c₂ x.length
  have hm := two_le_mOf d c₁ c₂ x.length
  set m := mOf d (c₁ + c₂ + 8) x.length
  rw [red, isYes_theInstance_iff five_not_mem_A0 (over_Kre _ _ _ _) (over_Lres _ _)
    (nil_not_mem_Kre _ _ _ _) (Lres_ne_nil _ _)]
  have hpre : (preL tm.q₀ x : List (Letter k State)) ≠ [] := by
    intro h; have := length_preL (k := k) tm.q₀ x; rw [h] at this; simp at this
  rw [cf_iff hm hpre (by rw [length_preL]; omega)]
  rw [tiles_iff tm hm (by omega) (bnd_of_space tm hcomp.2.2 (by omega))]
  obtain ⟨⟨u, hu, hout⟩, -, -⟩ := hcomp
  constructor
  · intro h
    by_contra hb
    have hb' : b = false := by simpa using hb
    subst hb'
    exact h ⟨u, hu, hout⟩
  · rintro rfl ⟨T, hT, hTout⟩
    have : tm.runFrom (tm.initCfg x) T = tm.runFrom (tm.initCfg x) u := by
      rcases le_total T u with h | h
      · exact (MultiTapeTM.runFrom_eq_of_halt tm _ h hT).symm
      · exact MultiTapeTM.runFrom_eq_of_halt tm _ h hu
    rw [this, hout] at hTout
    simp at hTout

end ProofGlue
