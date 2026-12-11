import Proof.Lang

/-!
# Correctness of the reduction
-/

namespace Proof

open Classical Turing

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St]

/-- The number of counter bits. -/
def mOf (d c : ℕ) (x : List Bool) : ℕ := x.length ^ d + x.length + c + 3

/-- The query produced by the reduction. -/
noncomputable def redQ (tm : MultiTapeTM k Bool St) (d c : ℕ) (x : List Bool) : Problem.UCRPQData :=
  ⟨[deltaQ (kN tm x (mOf d c x)) (lsN tm x (mOf d c x))]⟩

lemma mOf_pos (d c : ℕ) (x : List Bool) : 0 < mOf d c x := by simp [mOf]

lemma mOf_len (d c : ℕ) (x : List Bool) : x.length + 2 < 2 ^ mOf d c x := by
  have h1 : x.length + 3 < 2 ^ (x.length + 3) := Nat.lt_two_pow_self
  have h2 : 2 ^ (x.length + 3) ≤ 2 ^ mOf d c x := Nat.pow_le_pow_right (by norm_num) (by simp [mOf]; omega)
  omega

lemma mOf_space (d c₁ c₂ : ℕ) (x : List Bool) :
    c₁ * 2 ^ (x.length ^ d) + c₂ ≤ orig (mOf d (c₁ + c₂) x) := by
  simp only [orig, mOf]
  rw [show x.length ^ d + x.length + (c₁ + c₂) + 3 - 1 = x.length ^ d + (x.length + c₁ + c₂ + 2) by omega,
    pow_add]
  have h1 : 1 ≤ 2 ^ (x.length ^ d) := Nat.one_le_two_pow
  have h2 : c₁ + c₂ + 1 ≤ 2 ^ (x.length + c₁ + c₂ + 2) := by
    have := Nat.lt_two_pow_self (n := x.length + c₁ + c₂ + 2); omega
  calc c₁ * 2 ^ (x.length ^ d) + c₂ ≤ 2 ^ (x.length ^ d) * (c₁ + c₂ + 1) := by nlinarith
    _ ≤ 2 ^ (x.length ^ d) * 2 ^ (x.length + c₁ + c₂ + 2) := Nat.mul_le_mul_left _ h2

/-- Acceptance is determined by the decider's output. -/
lemma accept_iff {tm : MultiTapeTM k Bool St} {x : List Bool} {b : Bool}
    (hc : tm.Computes x [b]) :
    (∃ t, (runC tm x t).state = none ∧ (runC tm x t).output = [true]) ↔ b = true := by
  obtain ⟨u, hu, hou⟩ := hc
  have hu' : (runC tm x u).state = none := hu
  constructor
  · rintro ⟨t, ht, hot⟩
    have e1 := runC_halted tm (le_max_left t u) ht
    have e2 := runC_halted tm (le_max_right t u) hu'
    have : (runC tm x t).output = (runC tm x u).output := by rw [← e1, e2]
    rw [hot] at this
    have hou' : (runC tm x u).output = [b] := hou
    rw [hou'] at this; simp at this; exact this
  · rintro rfl; exact ⟨u, hu', hou⟩

/-- **Correctness of the reduction.** -/
theorem redQ_correct (tm : MultiTapeTM k Bool St) (d c₁ c₂ : ℕ) (x : List Bool) (b : Bool)
    (hc : tm.Computes x [b]) (hsp : tm.RunsInSpace x (c₁ * 2 ^ (x.length ^ d) + c₂)) :
    Problem.StronglyMinimal (redQ tm d (c₁ + c₂) x) ↔ b = true := by
  set m := mOf d (c₁ + c₂) x
  have hm := mOf_pos d (c₁ + c₂) x
  rw [redQ, stronglyMinimal_iff (hyps tm x hm), escape_iff_good tm x hm, ← accept_iff hc]
  constructor
  · rintro ⟨B, β, ls, hg⟩
    exact sound tm x hm (mOf_len d (c₁ + c₂) x) hg
  · intro hacc
    exact complete tm x hm (mOf_len d (c₁ + c₂) x) hsp (mOf_space d c₁ c₂ x) hacc

end Proof
