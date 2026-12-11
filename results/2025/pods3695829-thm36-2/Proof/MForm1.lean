import Proof.MSim6
import DescriptiveComplexity.Ordered

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Mem

variable {q : Param}

abbrev Lb (q : Param) : Language := (L q).sum Language.order
abbrev L1 (q : Param) : Language := (Lb q).sum (mBlock q).lang
abbrev L2 (q : Param) : Language := (L1 q).sum (mBlock q).lang

def symB (i : MI q) : (mBlock q).lang.Relations (mAr i) := ⟨i, rfl⟩
def sCur (i : MI q) : (L2 q).Relations (mAr i) := Sum.inl (Sum.inr (symB i))
def sNxt (i : MI q) : (L2 q).Relations (mAr i) := Sum.inr (symB i)
def sInp {n : ℕ} (R : (L q).Relations n) : (L2 q).Relations n := Sum.inl (Sum.inl (Sum.inl R))
def sB1 (i : MI q) : (L1 q).Relations (mAr i) := Sum.inr (symB i)
def sInp1 {n : ℕ} (R : (L q).Relations n) : (L1 q).Relations n := Sum.inl (Sum.inl R)

section Atoms
variable {Lg : Language} {γ : Type}
def atF {n : ℕ} (R : Lg.Relations n) (v : Fin n → γ) : Lg.Formula γ :=
  Relations.formula R fun k => Term.var (v k)
def eqV (x y : γ) : Lg.Formula γ := Term.equal (Term.var x) (Term.var y)
noncomputable def eqTup {n : ℕ} (v w : Fin n → γ) : Lg.Formula γ := Formula.iInf fun k => eqV (v k) (w k)
end Atoms

variable {A : Type} [(L q).Structure A] [LinearOrder A]

/-- Realization in the structure with two copies of the block. -/
def R2 (ρ σ : MSt q A) {γ : Type} (φ : (L2 q).Formula γ) (w : γ → A) : Prop :=
  @Formula.Realize (L2 q) A ((mBlock q).structure₂ (L := Lb q) ρ σ) γ φ w

/-- Realization in the structure with one copy of the block. -/
def R1 (ρ : MSt q A) {γ : Type} (φ : (L1 q).Formula γ) (w : γ → A) : Prop :=
  @Formula.Realize (L1 q) A ((mBlock q).structure₁ (L := Lb q) ρ) γ φ w

section R2
variable {ρ σ : MSt q A} {γ : Type} {w : γ → A}

@[simp] theorem R2_inf (φ ψ : (L2 q).Formula γ) : R2 ρ σ (φ ⊓ ψ) w ↔ R2 ρ σ φ w ∧ R2 ρ σ ψ w := by
  let _ := (mBlock q).structure₂ (L := Lb q) ρ σ; exact Formula.realize_inf
@[simp] theorem R2_sup (φ ψ : (L2 q).Formula γ) : R2 ρ σ (φ ⊔ ψ) w ↔ R2 ρ σ φ w ∨ R2 ρ σ ψ w := by
  let _ := (mBlock q).structure₂ (L := Lb q) ρ σ; exact Formula.realize_sup
@[simp] theorem R2_not (φ : (L2 q).Formula γ) : R2 ρ σ (∼φ) w ↔ ¬ R2 ρ σ φ w := by
  let _ := (mBlock q).structure₂ (L := Lb q) ρ σ; exact Formula.realize_not
@[simp] theorem R2_iff (φ ψ : (L2 q).Formula γ) : R2 ρ σ (φ.iff ψ) w ↔ (R2 ρ σ φ w ↔ R2 ρ σ ψ w) := by
  let _ := (mBlock q).structure₂ (L := Lb q) ρ σ; exact Formula.realize_iff
@[simp] theorem R2_imp (φ ψ : (L2 q).Formula γ) : R2 ρ σ (φ.imp ψ) w ↔ (R2 ρ σ φ w → R2 ρ σ ψ w) := by
  let _ := (mBlock q).structure₂ (L := Lb q) ρ σ; exact Formula.realize_imp
@[simp] theorem R2_top : R2 ρ σ (⊤ : (L2 q).Formula γ) w ↔ True := by
  let _ := (mBlock q).structure₂ (L := Lb q) ρ σ; exact Formula.realize_top
@[simp] theorem R2_bot : R2 ρ σ (⊥ : (L2 q).Formula γ) w ↔ False := by
  let _ := (mBlock q).structure₂ (L := Lb q) ρ σ; exact Formula.realize_bot
@[simp] theorem R2_iInf {β : Type} [Finite β] (f : β → (L2 q).Formula γ) :
    R2 ρ σ (Formula.iInf f) w ↔ ∀ b, R2 ρ σ (f b) w := by
  let _ := (mBlock q).structure₂ (L := Lb q) ρ σ; exact Formula.realize_iInf
@[simp] theorem R2_iSup {β : Type} [Finite β] (f : β → (L2 q).Formula γ) :
    R2 ρ σ (Formula.iSup f) w ↔ ∃ b, R2 ρ σ (f b) w := by
  let _ := (mBlock q).structure₂ (L := Lb q) ρ σ; exact Formula.realize_iSup
@[simp] theorem R2_iAlls {β : Type} [Finite β] (φ : (L2 q).Formula (γ ⊕ β)) :
    R2 ρ σ (Formula.iAlls β φ) w ↔ ∀ i : β → A, R2 ρ σ φ (Sum.elim w i) := by
  let _ := (mBlock q).structure₂ (L := Lb q) ρ σ; exact Formula.realize_iAlls
@[simp] theorem R2_iExs {β : Type} [Finite β] (φ : (L2 q).Formula (γ ⊕ β)) :
    R2 ρ σ (Formula.iExs β φ) w ↔ ∃ i : β → A, R2 ρ σ φ (Sum.elim w i) := by
  let _ := (mBlock q).structure₂ (L := Lb q) ρ σ; exact Formula.realize_iExs
@[simp] theorem R2_eqV (x y : γ) : R2 ρ σ (eqV x y) w ↔ w x = w y := by
  let _ := (mBlock q).structure₂ (L := Lb q) ρ σ
  simp [R2, eqV]
@[simp] theorem R2_eqTup {n : ℕ} (v v' : Fin n → γ) : R2 ρ σ (eqTup v v') w ↔ w ∘ v = w ∘ v' := by
  simp only [eqTup, R2_iInf, R2_eqV, funext_iff, Function.comp_apply]
@[simp] theorem R2_cur (i : MI q) (v : Fin (mAr i) → γ) : R2 ρ σ (atF (sCur i) v) w ↔ ρ i (w ∘ v) := by
  let _ := (mBlock q).structure₂ (L := Lb q) ρ σ
  simp only [R2, atF, Formula.realize_rel, Term.realize_var]; rfl
@[simp] theorem R2_nxt (i : MI q) (v : Fin (mAr i) → γ) : R2 ρ σ (atF (sNxt i) v) w ↔ σ i (w ∘ v) := by
  let _ := (mBlock q).structure₂ (L := Lb q) ρ σ
  simp only [R2, atF, Formula.realize_rel, Term.realize_var]; rfl
@[simp] theorem R2_inp {n : ℕ} (R : (L q).Relations n) (v : Fin n → γ) :
    R2 ρ σ (atF (sInp R) v) w ↔ RelMap R (w ∘ v) := by
  let _ := (mBlock q).structure₂ (L := Lb q) ρ σ
  simp only [R2, atF, Formula.realize_rel, Term.realize_var]; rfl
@[simp] theorem R2_dite {c : Prop} [Decidable c] (φ : c → (L2 q).Formula γ) (ψ : ¬c → (L2 q).Formula γ) :
    R2 ρ σ (if h : c then φ h else ψ h) w ↔ if h : c then R2 ρ σ (φ h) w else R2 ρ σ (ψ h) w := by
  split_ifs <;> rfl
@[simp] theorem R2_ite {c : Prop} [Decidable c] (φ ψ : (L2 q).Formula γ) :
    R2 ρ σ (if c then φ else ψ) w ↔ if c then R2 ρ σ φ w else R2 ρ σ ψ w := by
  split_ifs <;> rfl

end R2

section R1
variable {ρ : MSt q A} {γ : Type} {w : γ → A}

@[simp] theorem R1_inf (φ ψ : (L1 q).Formula γ) : R1 ρ (φ ⊓ ψ) w ↔ R1 ρ φ w ∧ R1 ρ ψ w := by
  let _ := (mBlock q).structure₁ (L := Lb q) ρ; exact Formula.realize_inf
@[simp] theorem R1_sup (φ ψ : (L1 q).Formula γ) : R1 ρ (φ ⊔ ψ) w ↔ R1 ρ φ w ∨ R1 ρ ψ w := by
  let _ := (mBlock q).structure₁ (L := Lb q) ρ; exact Formula.realize_sup
@[simp] theorem R1_not (φ : (L1 q).Formula γ) : R1 ρ (∼φ) w ↔ ¬ R1 ρ φ w := by
  let _ := (mBlock q).structure₁ (L := Lb q) ρ; exact Formula.realize_not
@[simp] theorem R1_iff (φ ψ : (L1 q).Formula γ) : R1 ρ (φ.iff ψ) w ↔ (R1 ρ φ w ↔ R1 ρ ψ w) := by
  let _ := (mBlock q).structure₁ (L := Lb q) ρ; exact Formula.realize_iff
@[simp] theorem R1_imp (φ ψ : (L1 q).Formula γ) : R1 ρ (φ.imp ψ) w ↔ (R1 ρ φ w → R1 ρ ψ w) := by
  let _ := (mBlock q).structure₁ (L := Lb q) ρ; exact Formula.realize_imp
@[simp] theorem R1_top : R1 ρ (⊤ : (L1 q).Formula γ) w ↔ True := by
  let _ := (mBlock q).structure₁ (L := Lb q) ρ; exact Formula.realize_top
@[simp] theorem R1_bot : R1 ρ (⊥ : (L1 q).Formula γ) w ↔ False := by
  let _ := (mBlock q).structure₁ (L := Lb q) ρ; exact Formula.realize_bot
@[simp] theorem R1_iInf {β : Type} [Finite β] (f : β → (L1 q).Formula γ) :
    R1 ρ (Formula.iInf f) w ↔ ∀ b, R1 ρ (f b) w := by
  let _ := (mBlock q).structure₁ (L := Lb q) ρ; exact Formula.realize_iInf
@[simp] theorem R1_iSup {β : Type} [Finite β] (f : β → (L1 q).Formula γ) :
    R1 ρ (Formula.iSup f) w ↔ ∃ b, R1 ρ (f b) w := by
  let _ := (mBlock q).structure₁ (L := Lb q) ρ; exact Formula.realize_iSup
@[simp] theorem R1_iAlls {β : Type} [Finite β] (φ : (L1 q).Formula (γ ⊕ β)) :
    R1 ρ (Formula.iAlls β φ) w ↔ ∀ i : β → A, R1 ρ φ (Sum.elim w i) := by
  let _ := (mBlock q).structure₁ (L := Lb q) ρ; exact Formula.realize_iAlls
@[simp] theorem R1_iExs {β : Type} [Finite β] (φ : (L1 q).Formula (γ ⊕ β)) :
    R1 ρ (Formula.iExs β φ) w ↔ ∃ i : β → A, R1 ρ φ (Sum.elim w i) := by
  let _ := (mBlock q).structure₁ (L := Lb q) ρ; exact Formula.realize_iExs
@[simp] theorem R1_eqV (x y : γ) : R1 ρ (eqV x y) w ↔ w x = w y := by
  let _ := (mBlock q).structure₁ (L := Lb q) ρ
  simp [R1, eqV]
@[simp] theorem R1_eqTup {n : ℕ} (v v' : Fin n → γ) : R1 ρ (eqTup v v') w ↔ w ∘ v = w ∘ v' := by
  simp only [eqTup, R1_iInf, R1_eqV, funext_iff, Function.comp_apply]
@[simp] theorem R1_blk (i : MI q) (v : Fin (mAr i) → γ) : R1 ρ (atF (sB1 i) v) w ↔ ρ i (w ∘ v) := by
  let _ := (mBlock q).structure₁ (L := Lb q) ρ
  simp only [R1, atF, Formula.realize_rel, Term.realize_var]; rfl
@[simp] theorem R1_inp {n : ℕ} (R : (L q).Relations n) (v : Fin n → γ) :
    R1 ρ (atF (sInp1 R) v) w ↔ RelMap R (w ∘ v) := by
  let _ := (mBlock q).structure₁ (L := Lb q) ρ
  simp only [R1, atF, Formula.realize_rel, Term.realize_var]; rfl
@[simp] theorem R1_dite {c : Prop} [Decidable c] (φ : c → (L1 q).Formula γ) (ψ : ¬c → (L1 q).Formula γ) :
    R1 ρ (if h : c then φ h else ψ h) w ↔ if h : c then R1 ρ (φ h) w else R1 ρ (ψ h) w := by
  split_ifs <;> rfl

end R1

end Mem
