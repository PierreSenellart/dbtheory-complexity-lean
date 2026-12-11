import Proof.Run

/-! # One-step behaviour of the automata -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B] [LinearOrder B]

@[simp] theorem Cond.eval_ite {α : Type} (σ : α → B) (p : Prop) [Decidable p] (φ ψ : Cond α) :
    (if p then φ else ψ).eval σ ↔ if p then φ.eval σ else ψ.eval σ := by
  split <;> rfl

@[simp] theorem Cond.eval_bc (σ : Fin 5 → B) (b : Bool) : (bc b).eval σ ↔ b = true := by
  cases b <;> simp [bc]

@[simp] theorem Cond.eval_bimp (σ : Fin 5 → B) (b : Bool) (φ : Cond (Fin 5)) :
    (bimp b φ).eval σ ↔ (b = true → φ.eval σ) := by
  cases b <;> simp [bimp]

@[simp] theorem Cond.eval_biff (σ : Fin 5 → B) (b : Bool) (φ : Cond (Fin 5)) :
    (biff b φ).eval σ ↔ (b = true ↔ φ.eval σ) := by
  cases b <;> simp [biff]

@[simp] theorem Cond.eval_pads (σ : Fin 5 → B) : pads.eval σ ↔ (∀ z, σ 1 ≤ z) ∧ ∀ z, σ 2 ≤ z := by
  simp [pads]

@[simp] theorem Cond.eval_padt (σ : Fin 5 → B) : padt.eval σ ↔ (∀ z, σ 3 ≤ z) ∧ ∀ z, σ 4 ≤ z := by
  simp [padt]

@[simp] theorem Cond.eval_nxt (σ : Fin 5 → B) (st : Bool) :
    (nxt st).eval σ ↔ if st then (∀ z, σ 2 ≤ z) ∧ ∀ z, WTLe z (σ 4) else Cond.WSucc (σ 4) (σ 2) := by
  cases st <;> simp [nxt]

@[simp] theorem Cond.eval_endB (σ : Fin 5 → B) : endB.eval σ ↔ ∀ z, WTLe (σ 2) z := by
  simp [endB]

@[simp] theorem bool_false_imp_not (b : Bool) (P : Prop) : (b = false → ¬P) ↔ (P → b = true) := by
  cases b <;> simp

variable (y : B) (s1 s2 : B) (c : Fin 8) (t : StTag × B × B)

theorem step_K (s : KT) : t ∈ (semNFA .K y).step (.K s, s1, s2) c ↔
    ∃ s', t.1 = .K s' ∧ (kStep s c s').eval ![y, s1, s2, t.2.1, t.2.2] := by
  rcases t with ⟨σ', t1, t2⟩
  cases σ' <;> simp [semNFA, stepCond]

theorem step_Z {o : OTag} (ho : o ≠ .K) (s : ZT) : t ∈ (semNFA o y).step (.Z s, s1, s2) c ↔
    ∃ s', t.1 = .Z s' ∧ (zStep s c s').eval ![y, s1, s2, t.2.1, t.2.2] := by
  rcases t with ⟨σ', t1, t2⟩
  cases σ' <;> cases o <;> simp_all [semNFA, stepCond]

theorem step_I {o : OTag} (ho : o ≠ .K) (s : IT) : t ∈ (semNFA o y).step (.I s, s1, s2) c ↔
    ∃ s', t.1 = .I s' ∧ (iStep s c s').eval ![y, s1, s2, t.2.1, t.2.2] := by
  rcases t with ⟨σ', t1, t2⟩
  cases σ' <;> cases o <;> simp_all [semNFA, stepCond]

theorem step_F {o : OTag} (ho : o ≠ .K) (s : FT) : t ∈ (semNFA o y).step (.F s, s1, s2) c ↔
    ∃ s', t.1 = .F s' ∧ (fStep s c s').eval ![y, s1, s2, t.2.1, t.2.2] := by
  rcases t with ⟨σ', t1, t2⟩
  cases σ' <;> cases o <;> simp_all [semNFA, stepCond]

theorem step_G (s : GT) : t ∈ (semNFA .Ly y).step (.G s, s1, s2) c ↔
    ∃ s', t.1 = .G s' ∧ (gStep s c s').eval ![y, s1, s2, t.2.1, t.2.2] := by
  rcases t with ⟨σ', t1, t2⟩
  cases σ' <;> simp [semNFA, stepCond]

theorem step_V (s : VT) : t ∈ (semNFA .L0 y).step (.V s, s1, s2) c ↔
    ∃ s', t.1 = .V s' ∧ (vStep s c s').eval ![y, s1, s2, t.2.1, t.2.2] := by
  rcases t with ⟨σ', t1, t2⟩
  cases σ' <;> simp [semNFA, stepCond]

theorem start_iff (o : OTag) (y : B) (s : StTag × B × B) :
    s ∈ (semNFA o y).start ↔ (initCond o s.1).eval ![y, s.2.1, s.2.2] := Iff.rfl

theorem accept_iff (o : OTag) (y : B) (s : StTag × B × B) :
    s ∈ (semNFA o y).accept ↔ (finalCond o s.1).eval ![y, s.2.1, s.2.2] := Iff.rfl

end Proof
