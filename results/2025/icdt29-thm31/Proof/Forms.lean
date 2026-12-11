import Proof.Pos

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Builders

variable {n : ℕ} {α : Type}

noncomputable def fLe (x y : α) : (LX n).Formula α := fEq x y ⊔ fLt x y
noncomputable def fTS (x : α) : (LX n).Formula α := fSymIn Sym.isStart x
noncomputable def fKind (K : Kind) (x : α) : (LX n).Formula α :=
  fSymIn (fun c => decide (c.kind = some K)) x
noncomputable def fKSat (p : Option Kind → Bool) (x : α) : (LX n).Formula α :=
  fSymIn (fun c => p c.kind) x
noncomputable def fTal (x : α) : (LX n).Formula α := fSym .tally x

noncomputable def fIsMin (x : α) : (LX n).Formula α := fo%[x] ∀ y, ¬ fLt⟨y, x⟩
noncomputable def fSucc (x y : α) : (LX n).Formula α :=
  fo%[x, y] fLt⟨x, y⟩ ∧ ∀ z, ¬ (fLt⟨x, z⟩ ∧ fLt⟨z, y⟩)
noncomputable def fInTok (p x : α) : (LX n).Formula α :=
  fo%[p, x] fLe⟨p, x⟩ ∧ ∀ y, fLt⟨p, y⟩ → fLe⟨y, x⟩ → ¬ fTS⟨y⟩
noncomputable def fPrevTok (q' q : α) : (LX n).Formula α :=
  fo%[q', q] fTS⟨q'⟩ ∧ fLt⟨q', q⟩ ∧ ∀ y, fLt⟨q', y⟩ → fLt⟨y, q⟩ → ¬ fTS⟨y⟩
noncomputable def fInRule (r x : α) : (LX n).Formula α :=
  fo%[r, x] fTS⟨r⟩ ∧ (fKind .head)⟨r⟩ ∧ fLe⟨r, x⟩ ∧ (fKSat isRuleK)⟨x⟩ ∧
    ∀ y, fLt⟨r, y⟩ → fLe⟨y, x⟩ → ¬ (fTS⟨y⟩ ∧ (fKind .head)⟨y⟩)
noncomputable def fInAtom (p x : α) : (LX n).Formula α :=
  fo%[p, x] fTS⟨p⟩ ∧ (fKSat isAtomK)⟨p⟩ ∧ fLt⟨p, x⟩ ∧ (fKSat isItemK)⟨x⟩ ∧
    ∀ y, fLt⟨p, y⟩ → fLe⟨y, x⟩ → ¬ (fTS⟨y⟩ ∧ (fKSat isAtomK)⟨y⟩)

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] (ρs : Fin n → blk.Assignment A)
  (v : α → A)

@[simp, fo_rw] theorem realize_fLe (x y : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fLe x y) v ↔ Le' (v x) (v y) := by
  unfold fLe; fo_simp; rfl

@[simp, fo_rw] theorem realize_fTS (x : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fTS x) v ↔ TS (v x) := by
  unfold fTS; fo_simp; rfl

@[simp, fo_rw] theorem realize_fKind (K : Kind) (x : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fKind K x) v ↔ KindIs K (v x) := by
  unfold fKind; fo_simp; simp only [decide_eq_true_eq]; rfl

@[simp, fo_rw] theorem realize_fKSat (p : Option Kind → Bool) (x : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fKSat p x) v ↔ KindSat p (v x) := by
  unfold fKSat; fo_simp; rfl

@[simp, fo_rw] theorem realize_fTal (x : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fTal x) v ↔ IsTal (v x) := by
  unfold fTal; fo_simp; rfl

@[simp, fo_rw] theorem realize_fIsMin (x : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fIsMin x) v ↔ IsMin (v x) := by
  unfold fIsMin; fo_simp; rfl

@[simp, fo_rw] theorem realize_fSucc (x y : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fSucc x y) v ↔ Succ (v x) (v y) := by
  unfold fSucc; fo_simp; rfl

@[simp, fo_rw] theorem realize_fInTok (p x : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fInTok p x) v ↔ InTok (v p) (v x) := by
  unfold fInTok; fo_simp; rfl

@[simp, fo_rw] theorem realize_fPrevTok (q' q : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fPrevTok q' q) v ↔ PrevTok (v q') (v q) := by
  unfold fPrevTok; fo_simp; rfl

@[simp, fo_rw] theorem realize_fInRule (r x : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fInRule r x) v ↔ InRule (v r) (v x) := by
  unfold fInRule; fo_simp; rfl

@[simp, fo_rw] theorem realize_fInAtom (p x : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fInAtom p x) v ↔ InAtom (v p) (v x) := by
  unfold fInAtom; fo_simp; rfl

end Builders

end FCD
