import Proof.PartBRun
import Spec

/-!
# The reduction from an arbitrary problem in `EXPSPACE`
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Glue

open Turing Turing.MultiTapeTM PartB Cslib.Complexity

theorem space_le_Z (c₁ c₂ m : ℕ) :
    c₁ * 2 ^ m + c₂ + 1 ≤ 2 ^ (m + c₁ + c₂ + 2 - 1) := by
  have h1 : c₁ < 2 ^ c₁ := Nat.lt_two_pow_self
  have h2 : c₂ < 2 ^ c₂ := Nat.lt_two_pow_self
  have e : m + c₁ + c₂ + 2 - 1 = (m + c₁ + c₂) + 1 := by omega
  rw [e, pow_succ, pow_add, pow_add]
  have hm := Nat.two_pow_pos m
  have hc₁ := Nat.two_pow_pos c₁
  have hc₂ := Nat.two_pow_pos c₂
  have a1 : c₁ * 2 ^ m ≤ 2 ^ c₁ * 2 ^ m - 2 ^ m := by
    have : (c₁ + 1) * 2 ^ m ≤ 2 ^ c₁ * 2 ^ m := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul] at this; omega
  have a2 : 2 ^ m * 2 ^ c₁ ≤ 2 ^ m * 2 ^ c₁ * 2 ^ c₂ := Nat.le_mul_of_pos_right _ hc₂
  have a3 : 2 ^ c₂ ≤ 2 ^ m * 2 ^ c₁ * 2 ^ c₂ := by
    have : 1 ≤ 2 ^ m * 2 ^ c₁ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 2 ^ c₂ = 1 * 2 ^ c₂ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ this
  rw [Nat.mul_comm (2 ^ c₁) (2 ^ m)] at a1
  omega

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The number of counter bits used for inputs of length `n`. -/
def Nb (d c₁ c₂ n : ℕ) : ℕ := n ^ d + c₁ + c₂ + 2

/-- Acceptance by a deterministic machine computing `[b]`. -/
theorem accepts_iff_of_computes (M : MultiTapeTM k Bool Q) (x : List Bool) {b : Bool}
    (h : M.Computes x [b]) :
    (∃ T, (cfg M x T).state = none ∧ (cfg M x T).output = [true]) ↔ b = true := by
  obtain ⟨u, hu, hout⟩ := h
  constructor
  · rintro ⟨T, hT, hTout⟩
    have : cfg M x T = M.runFrom (M.initCfg x) u := by
      unfold cfg
      rcases le_total T u with h | h
      · exact (M.runFrom_eq_of_halt _ h hT).symm
      · exact M.runFrom_eq_of_halt _ h hu
    rw [this, hout] at hTout
    simpa using hTout.symm
  · rintro rfl
    exact ⟨u, hu, hout⟩

end Glue
