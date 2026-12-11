import Mathlib

/-!
# Explicit polynomial terms with natural coefficients

Mathlib's `Poly` is a subtype of functions. We decompose every `Poly` as a difference of two
explicit terms with natural-number coefficients, which can then be compiled into filter
formulas and bounded.
-/

open Dioph

namespace H10

/-- Polynomial terms with natural-number constants over variables `γ`. -/
inductive NTerm (γ : Type) : Type
  | var : γ → NTerm γ
  | const : ℕ → NTerm γ
  | add : NTerm γ → NTerm γ → NTerm γ
  | mul : NTerm γ → NTerm γ → NTerm γ

namespace NTerm

variable {γ : Type}

/-- Evaluation of a term. -/
def eval (x : γ → ℕ) : NTerm γ → ℕ
  | var a => x a
  | const n => n
  | add P Q => P.eval x + Q.eval x
  | mul P Q => P.eval x * Q.eval x

/-- The variables occurring in a term. -/
def vars : NTerm γ → List γ
  | var a => [a]
  | const _ => []
  | add P Q => P.vars ++ Q.vars
  | mul P Q => P.vars ++ Q.vars

theorem eval_congr (P : NTerm γ) (x y : γ → ℕ) (h : ∀ a ∈ P.vars, x a = y a) :
    P.eval x = P.eval y := by
  induction P with
  | var a => exact h a (by simp [vars])
  | const n => rfl
  | add P Q ihP ihQ =>
    simp only [eval]
    rw [ihP fun a ha => h a (by simp [vars, ha]), ihQ fun a ha => h a (by simp [vars, ha])]
  | mul P Q ihP ihQ =>
    simp only [eval]
    rw [ihP fun a ha => h a (by simp [vars, ha]), ihQ fun a ha => h a (by simp [vars, ha])]

theorem eval_mono (P : NTerm γ) (x y : γ → ℕ) (h : ∀ a ∈ P.vars, x a ≤ y a) :
    P.eval x ≤ P.eval y := by
  induction P with
  | var a => exact h a (by simp [vars])
  | const n => exact le_rfl
  | add P Q ihP ihQ =>
    exact Nat.add_le_add (ihP fun a ha => h a (by simp [vars, ha]))
      (ihQ fun a ha => h a (by simp [vars, ha]))
  | mul P Q ihP ihQ =>
    exact Nat.mul_le_mul (ihP fun a ha => h a (by simp [vars, ha]))
      (ihQ fun a ha => h a (by simp [vars, ha]))

theorem eval_modEq (P : NTerm γ) (x y : γ → ℕ) (n : ℕ) (h : ∀ a ∈ P.vars, x a ≡ y a [MOD n]) :
    P.eval x ≡ P.eval y [MOD n] := by
  induction P with
  | var a => exact h a (by simp [vars])
  | const _ => rfl
  | add P Q ihP ihQ =>
    exact Nat.ModEq.add (ihP fun a ha => h a (by simp [vars, ha]))
      (ihQ fun a ha => h a (by simp [vars, ha]))
  | mul P Q ihP ihQ =>
    exact Nat.ModEq.mul (ihP fun a ha => h a (by simp [vars, ha]))
      (ihQ fun a ha => h a (by simp [vars, ha]))

theorem eval_dioph {δ : Type} (P : NTerm γ) (g : γ → (δ → ℕ) → ℕ) (hg : ∀ a, DiophFn (g a)) :
    DiophFn fun z => P.eval (fun a => g a z) := by
  induction P with
  | var a => exact hg a
  | const n => exact const_dioph n
  | add P Q ihP ihQ => exact add_dioph ihP ihQ
  | mul P Q ihP ihQ => exact mul_dioph ihP ihQ

/-- Every Mathlib polynomial is a difference of two `NTerm`s. -/
theorem exists_of_isPoly {f : (γ → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ P N : NTerm γ, ∀ x, f x = (P.eval x : ℤ) - N.eval x := by
  induction hf with
  | proj i => exact ⟨var i, const 0, fun x => by simp [eval]⟩
  | const n => exact ⟨const n.toNat, const (-n).toNat, fun x => by simp [eval]⟩
  | sub _ _ ihf ihg =>
    obtain ⟨P1, N1, h1⟩ := ihf
    obtain ⟨P2, N2, h2⟩ := ihg
    exact ⟨add P1 N2, add N1 P2, fun x => by beta_reduce; rw [h1, h2]; simp [eval]; ring⟩
  | mul _ _ ihf ihg =>
    obtain ⟨P1, N1, h1⟩ := ihf
    obtain ⟨P2, N2, h2⟩ := ihg
    exact ⟨add (mul P1 P2) (mul N1 N2), add (mul P1 N2) (mul N1 P2),
      fun x => by beta_reduce; rw [h1, h2]; simp [eval]; ring⟩

end NTerm

/-- A Diophantine set is defined by an equation between two `NTerm`s. -/
theorem exists_nterm_of_dioph {α : Type} {S : Set (α → ℕ)} (d : Dioph S) :
    ∃ (β : Type) (P N : NTerm (α ⊕ β)), ∀ v, v ∈ S ↔
      ∃ t : β → ℕ, P.eval (Sum.elim v t) = N.eval (Sum.elim v t) := by
  obtain ⟨β, p, hp⟩ := d
  obtain ⟨P, N, hPN⟩ := NTerm.exists_of_isPoly p.isPoly
  refine ⟨β, P, N, fun v => (hp v).trans ?_⟩
  refine exists_congr fun t => ?_
  have := hPN (Sum.elim v t)
  constructor
  · intro h
    have : (P.eval (Sum.elim v t) : ℤ) - N.eval (Sum.elim v t) = 0 := by
      rw [← this]; exact h
    omega
  · intro h
    show p (Sum.elim v t) = 0
    rw [this, h, sub_self]

end H10
