import Proof.HSem
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Syntax

/-!
# Hardness: first-order formulas over the ordered machine vocabulary

Builders for the predicates of `Proof.HSem`, with their realization lemmas.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The ordered machine vocabulary. -/
abbrev LT : Language := Language.turing.sum Language.order

/-- Machine symbols in `LT`. -/
abbrev rPosn : LT.Relations 1 := Sum.inl tmPosn
@[inherit_doc rPosn] abbrev rTr : LT.Relations 1 := Sum.inl tmTr
@[inherit_doc rPosn] abbrev rStart : LT.Relations 1 := Sum.inl tmStart
@[inherit_doc rPosn] abbrev rAcc : LT.Relations 1 := Sum.inl tmAcc
@[inherit_doc rPosn] abbrev rBlank : LT.Relations 1 := Sum.inl tmBlank
@[inherit_doc rPosn] abbrev rRight : LT.Relations 1 := Sum.inl tmRight
@[inherit_doc rPosn] abbrev rLe : LT.Relations 2 := Sum.inl tmLe
@[inherit_doc rPosn] abbrev rSrc : LT.Relations 2 := Sum.inl tmSrc
@[inherit_doc rPosn] abbrev rRead : LT.Relations 2 := Sum.inl tmRead
@[inherit_doc rPosn] abbrev rDst : LT.Relations 2 := Sum.inl tmDst
@[inherit_doc rPosn] abbrev rWrite : LT.Relations 2 := Sum.inl tmWrite
@[inherit_doc rPosn] abbrev rInp : LT.Relations 2 := Sum.inl tmInp

section Builders

variable {α : Type}

/-- `x ≤ y`. -/
noncomputable abbrev fLe (x y : α) : LT.Formula α := leF x y
/-- `x < y`. -/
noncomputable abbrev fLtO (x y : α) : LT.Formula α := ltF x y

/-- The least element. -/
noncomputable def fMin (x : α) : LT.Formula α := fo%[x] ∀ y, fLe⟨x, y⟩
/-- The slot order. -/
noncomputable def fSlLt (p a p' a' : α) : LT.Formula α :=
  fo%[p, a, p', a'] fLtO⟨p, p'⟩ ∨ (p ≐ p' ∧ fLtO⟨a, a'⟩)
/-- The first slot. -/
noncomputable def fFirstS (p a : α) : LT.Formula α :=
  fo%[p, a] rPosn(p) ∧ ∀ p' a', rPosn(p') → ¬ fSlLt⟨p', a', p, a⟩
/-- The last slot. -/
noncomputable def fLastS (p a : α) : LT.Formula α :=
  fo%[p, a] rPosn(p) ∧ ∀ p' a', rPosn(p') → ¬ fSlLt⟨p, a, p', a'⟩
/-- The next slot. -/
noncomputable def fNextS (p a p' a' : α) : LT.Formula α :=
  fo%[p, a, p', a'] rPosn(p) ∧ rPosn(p') ∧ fSlLt⟨p, a, p', a'⟩ ∧
    ∀ p'' a'', rPosn(p'') → ¬ (fSlLt⟨p, a, p'', a''⟩ ∧ fSlLt⟨p'', a'', p', a'⟩)
/-- The initial tape. -/
noncomputable def fITape (p a : α) : LT.Formula α :=
  fo%[p, a] rInp(p, a) ∨ ((∀ b, ¬ rInp(p, b)) ∧ rBlank(a))
/-- The lowest position. -/
noncomputable def fMinPos (h : α) : LT.Formula α :=
  fo%[h] rPosn(h) ∧ ∀ q, rPosn(q) → rLe(h, q)
/-- The next position. -/
noncomputable def fSuccPos (p q : α) : LT.Formula α :=
  fo%[p, q] rPosn(p) ∧ rPosn(q) ∧ rLe(p, q) ∧ ¬ (p ≐ q) ∧
    ∀ r, rPosn(r) → rLe(p, r) → rLe(r, q) → (r ≐ p ∨ r ≐ q)
/-- The head move. -/
noncomputable def fMove (τ h h' : α) : LT.Formula α :=
  fo%[τ, h, h'] (rRight(τ) ∧ fSuccPos⟨h, h'⟩) ∨ (¬ rRight(τ) ∧ fSuccPos⟨h', h⟩)
/-- The head slot is read. -/
noncomputable def fReadAtLast (τ h : α) : LT.Formula α :=
  fo%[τ, h] ∀ p a, fLastS⟨p, a⟩ → p ≐ h → rRead(τ, a)
/-- The machine is well-formed. -/
noncomputable def fMWF : LT.Formula α :=
  fo% ((∀ a, rLe(a, a)) ∧ (∀ a b c, rLe(a, b) → rLe(b, c) → rLe(a, c)) ∧
      (∀ a b, rLe(a, b) → rLe(b, a) → a ≐ b) ∧ (∀ a b, rLe(a, b) ∨ rLe(b, a))) ∧
    (∃ p, rPosn(p)) ∧ (∀ p a b, rInp(p, a) → rInp(p, b) → a ≐ b) ∧
    (∃ b, rBlank(b)) ∧ (∀ a b, rBlank(a) → rBlank(b) → a ≐ b)

end Builders

section Realize

variable {A : Type} [Language.turing.Structure A] [LinearOrder A] {α : Type} (v : α → A)

/-- The unfolding simp set. -/
macro "h_unfold" : tactic => `(tactic| simp only [Formula.realize_iAlls,
  Formula.realize_iExs, Formula.realize_inf, Formula.realize_sup, Formula.realize_imp,
  Formula.realize_not, Formula.realize_iff, Formula.realize_rel₁, Formula.realize_rel₂,
  Formula.realize_equal, Term.realize_var, Formula.realize_iInf,
  Formula.realize_iSup, Sum.elim_inr, Sum.elim_inl, forall_vec1, exists_vec1, forall_vec2,
  exists_vec2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
  Formula.realize_top, Formula.realize_bot, realize_leF, realize_ltF, DescriptiveComplexity.relMap_sumInl,
  Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi,
  Fin.cons_zero, Fin.cons_succ])

@[simp] theorem realize_fMin (x : α) : (fMin x).Realize v ↔ IsMinA (v x) := by
  rw [fMin]; h_unfold; rfl

@[simp] theorem realize_fSlLt (p a p' a' : α) :
    (fSlLt p a p' a').Realize v ↔ SlLt (v p) (v a) (v p') (v a') := by
  rw [fSlLt]; h_unfold; rfl

@[simp] theorem realize_fFirstS (p a : α) :
    (fFirstS p a).Realize v ↔ FirstSlot (v p) (v a) := by
  rw [fFirstS]; h_unfold; simp only [realize_fSlLt]; rfl

@[simp] theorem realize_fLastS (p a : α) :
    (fLastS p a).Realize v ↔ LastSlot (v p) (v a) := by
  rw [fLastS]; h_unfold; simp only [realize_fSlLt]; rfl

@[simp] theorem realize_fNextS (p a p' a' : α) :
    (fNextS p a p' a').Realize v ↔ NextSlot (v p) (v a) (v p') (v a') := by
  rw [fNextS]; h_unfold; simp only [realize_fSlLt]; rfl

@[simp] theorem realize_fITape (p a : α) :
    (fITape p a).Realize v ↔ ITape (v p) (v a) := by
  rw [fITape]; h_unfold; rfl

@[simp] theorem realize_fMinPos (h : α) :
    (fMinPos h).Realize v ↔ MinPos TMLe TMPosn (v h) := by
  rw [fMinPos]; h_unfold; rfl

@[simp] theorem realize_fSuccPos (p q : α) :
    (fSuccPos p q).Realize v ↔ SuccPos TMLe TMPosn (v p) (v q) := by
  rw [fSuccPos]; h_unfold; rfl

@[simp] theorem realize_fMove (τ h h' : α) :
    (fMove τ h h').Realize v ↔ Move (v τ) (v h) (v h') := by
  rw [fMove]; h_unfold; simp only [realize_fSuccPos]; rfl

@[simp] theorem realize_fReadAtLast (τ h : α) :
    (fReadAtLast τ h).Realize v ↔ ReadAtLast (v τ) (v h) := by
  rw [fReadAtLast]; h_unfold; simp only [realize_fLastS]; rfl

@[simp] theorem realize_fMWF : (fMWF (α := α)).Realize v ↔ MWF A := by
  rw [fMWF]; h_unfold; rfl

end Realize

/-! ### Tuple builders -/

section Tuples

variable {α : Type}

open Classical

/-- Equality of variables. -/
noncomputable def fEq (x y : α) : LT.Formula α := (Term.var x).equal (Term.var y)
/-- A unary atom. -/
noncomputable def fR1 (R : LT.Relations 1) (x : α) : LT.Formula α := R.formula₁ (Term.var x)
/-- A binary atom. -/
noncomputable def fR2 (R : LT.Relations 2) (x y : α) : LT.Formula α :=
  R.formula₂ (Term.var x) (Term.var y)
/-- A formula guarded by a Lean proposition. -/
noncomputable def fIf (c : Prop) (φ : LT.Formula α) : LT.Formula α := if c then φ else ⊥

/-- Some start state is accepting. -/
noncomputable def fStartAcc : LT.Formula α := fo% ∃ q, rStart(q) ∧ rAcc(q)
/-- The transition applies in a start state. -/
noncomputable def fStartSrc (τ : α) : LT.Formula α := fo%[τ] ∃ q, rStart(q) ∧ rSrc(τ, q)
/-- The second transition can follow the first. -/
noncomputable def fDstSrc (τ τ' : α) : LT.Formula α :=
  fo%[τ, τ'] ∃ q, rDst(τ, q) ∧ rSrc(τ', q)
/-- The transition leads to an accepting state. -/
noncomputable def fDstAcc (τ : α) : LT.Formula α := fo%[τ] ∃ q, rDst(τ, q) ∧ rAcc(q)
/-- The head can move. -/
noncomputable def fExMove (τ h : α) : LT.Formula α := fo%[τ, h] ∃ h', fMove⟨τ, h, h'⟩

/-- All coordinates minimal. -/
noncomputable def fAllMin (x : Fin 5 → α) : LT.Formula α := Formula.iInf fun i => fMin (x i)
/-- Coordinates `2, 3, 4` minimal. -/
noncomputable def fTail2 (x : Fin 5 → α) : LT.Formula α := fMin (x 2) ⊓ (fMin (x 3) ⊓ fMin (x 4))
/-- Coordinates `3, 4` minimal. -/
noncomputable def fTail3 (x : Fin 5 → α) : LT.Formula α := fMin (x 3) ⊓ fMin (x 4)
/-- The clock tuple of a slot. -/
noncomputable def fClockT (p a : α) (y : Fin 5 → α) : LT.Formula α :=
  fEq (y 0) p ⊓ (fEq (y 1) a ⊓ fTail2 y)
/-- Equal tuples. -/
noncomputable def fEqT (x y : Fin 5 → α) : LT.Formula α := Formula.iInf fun i => fEq (x i) (y i)
/-- Lexicographic order of tuples. -/
noncomputable def fLexLt (x y : Fin 5 → α) : LT.Formula α :=
  Formula.iSup fun i : Fin 5 =>
    (Formula.iInf fun j : Fin 5 => if j < i then fEq (x j) (y j) else ⊤) ⊓ fLtO (x i) (y i)
/-- The slot of a guarded transition. -/
noncomputable def fSlotOf (k : TK) (x : Fin 5 → α) (p a : α) : LT.Formula α :=
  if atLast k then fLastS p a else fEq p (x 3) ⊓ fEq a (x 4)
/-- The new bit. -/
noncomputable def fNewBit (k : TK) (x : Fin 5 → α) (p a : α) : LT.Formula α :=
  if bit1 k then ∼(fEq p (x 2)) ⊔ fEq a (x 1) else fEq p (x 2) ⊓ fEq a (x 1)

/-- The domain of transition tags. -/
noncomputable def fTDom (k : TK) (x : Fin 5 → α) : LT.Formula α :=
  fMWF ⊓ match k with
  | .t0 => fAllMin x
  | .ti => fR1 rPosn (x 0) ⊓ (∼(fLastS (x 0) (x 1)) ⊓ fTail2 x)
  | .til => fR1 rTr (x 0) ⊓ (fStartSrc (x 0) ⊓ (fR2 rWrite (x 0) (x 1) ⊓ fTail2 x))
  | .tia => fAllMin x ⊓ fStartAcc
  | .tm0 => fR1 rTr (x 0) ⊓ (fR1 rPosn (x 2) ⊓ (fR1 rPosn (x 3) ⊓ ∼(fLastS (x 3) (x 4))))
  | .tm1 => fR1 rTr (x 0) ⊓ (fR1 rPosn (x 2) ⊓ (fR1 rPosn (x 3) ⊓ (∼(fLastS (x 3) (x 4)) ⊓
      (fEq (x 3) (x 2)).imp (fR2 rRead (x 0) (x 4)))))
  | .tml0 => fR1 rTr (x 0) ⊓ (fR1 rPosn (x 2) ⊓ (fR1 rTr (x 3) ⊓ (fDstSrc (x 0) (x 3) ⊓
      (fR2 rWrite (x 3) (x 4) ⊓ fExMove (x 0) (x 2)))))
  | .tml1 => fR1 rTr (x 0) ⊓ (fR1 rPosn (x 2) ⊓ (fR1 rTr (x 3) ⊓ (fDstSrc (x 0) (x 3) ⊓
      (fR2 rWrite (x 3) (x 4) ⊓ (fExMove (x 0) (x 2) ⊓ fReadAtLast (x 0) (x 2))))))
  | .tma0 => fR1 rTr (x 0) ⊓ (fR1 rPosn (x 2) ⊓ (fDstAcc (x 0) ⊓ (fExMove (x 0) (x 2) ⊓
      fTail3 x)))
  | .tma1 => fR1 rTr (x 0) ⊓ (fR1 rPosn (x 2) ⊓ (fDstAcc (x 0) ⊓ (fExMove (x 0) (x 2) ⊓
      (fTail3 x ⊓ fReadAtLast (x 0) (x 2)))))
  | .g1 => fAllMin x
  | .g2 => fAllMin x

/-- The domain of index tags. -/
noncomputable def fIDom : IK → (Fin 5 → α) → LT.Formula α
  | .init, x => fAllMin x
  | .acc, x => fAllMin x
  | .ci, x => fR1 rPosn (x 0) ⊓ fTail2 x
  | .cr, x => fR1 rTr (x 0) ⊓ (fR1 rPosn (x 2) ⊓ fR1 rPosn (x 3))
  | .z, x => fR1 rPosn (x 0) ⊓ fTail2 x
  | .w, x => fR1 rPosn (x 0) ⊓ fTail2 x
  | .v k, x => fTDom k x

/-- The domain of tags. -/
noncomputable def fHDom : HT → (Fin 5 → α) → LT.Formula α
  | .idx i => fIDom i
  | .tr k => fTDom k
  | .pn k => fTDom k
  | .gn k _ => fTDom k

/-- The source of a transition. -/
noncomputable def fSrcR (k : TK) (x : Fin 5 → α) (t : HT) (y : Fin 5 → α) : LT.Formula α :=
  match k with
  | .t0 => fIf (t = .idx .init) (fAllMin y)
  | .ti => fIf (t = .idx .ci) (fClockT (x 0) (x 1) y)
  | .til | .tia => fIf (t = .idx .ci) (fLastS (y 0) (y 1) ⊓ fTail2 y)
  | .tm0 | .tm1 => fIf (t = .idx .cr) (fEqT y x)
  | .tml0 | .tml1 | .tma0 | .tma1 => fIf (t = .idx .cr)
      (fEq (y 0) (x 0) ⊓ (fEq (y 1) (x 1) ⊓ (fEq (y 2) (x 2) ⊓ fLastS (y 3) (y 4))))
  | .g1 | .g2 => fIf (t = .idx .acc) (fAllMin y)

/-- The target of a transition. -/
noncomputable def fDstR (k : TK) (x : Fin 5 → α) (t : HT) (y : Fin 5 → α) : LT.Formula α :=
  match k with
  | .t0 => fIf (t = .idx .ci) (fFirstS (y 0) (y 1) ⊓ fTail2 y)
  | .ti => fIf (t = .idx .ci) (fNextS (x 0) (x 1) (y 0) (y 1) ⊓ fTail2 y)
  | .til => fIf (t = .idx .cr) (fEq (y 0) (x 0) ⊓ (fEq (y 1) (x 1) ⊓ (fMinPos (y 2) ⊓
      fFirstS (y 3) (y 4))))
  | .tm0 | .tm1 => fIf (t = .idx .cr) (fEq (y 0) (x 0) ⊓ (fEq (y 1) (x 1) ⊓ (fEq (y 2) (x 2) ⊓
      fNextS (x 3) (x 4) (y 3) (y 4))))
  | .tml0 | .tml1 => fIf (t = .idx .cr) (fEq (y 0) (x 3) ⊓ (fEq (y 1) (x 4) ⊓
      (fMove (x 0) (x 2) (y 2) ⊓ fFirstS (y 3) (y 4))))
  | .tia | .tma0 | .tma1 | .g1 | .g2 => fIf (t = .idx .acc) (fAllMin y)

/-- The resets of a transition. -/
noncomputable def fResetR (k : TK) (x : Fin 5 → α) (t : HT) (y : Fin 5 → α) : LT.Formula α :=
  match k with
  | .t0 => fIf (t = .idx .w ∨ t = .idx .z) (fR1 rPosn (y 0) ⊓ fTail2 y)
  | .ti => fClockT (x 0) (x 1) y ⊓ (fIf (t = .idx .w) ⊤ ⊔ fIf (t = .idx .z) (fITape (x 0) (x 1)))
  | .til | .tia => fLastS (y 0) (y 1) ⊓ (fTail2 y ⊓
      (fIf (t = .idx .w) ⊤ ⊔ fIf (t = .idx .z) (fITape (y 0) (y 1))))
  | .tm0 | .tm1 | .tml0 | .tml1 | .tma0 | .tma1 =>
      fSlotOf k x (y 0) (y 1) ⊓ (fTail2 y ⊓
        (fIf (t = .idx .w) ⊤ ⊔ fIf (t = .idx .z) (fNewBit k x (y 0) (y 1))))
  | .g1 => ⊥
  | .g2 => fIf (t = .idx .w) (fFirstS (y 0) (y 1) ⊓ fTail2 y)

end Tuples

section RealizeT

variable {A : Type} [Language.turing.Structure A] [LinearOrder A] {α : Type} (v : α → A)

open Classical

@[simp] theorem realize_fEq (x y : α) : (fEq x y).Realize v ↔ v x = v y := by
  simp [fEq]
@[simp] theorem realize_fR1 (R : LT.Relations 1) (x : α) :
    (fR1 R x).Realize v ↔ RelMap R ![v x] := by
  unfold fR1; exact Formula.realize_rel₁
@[simp] theorem realize_fR2 (R : LT.Relations 2) (x y : α) :
    (fR2 R x y).Realize v ↔ RelMap R ![v x, v y] := by
  unfold fR2; exact Formula.realize_rel₂
@[simp] theorem realize_fIf (c : Prop) (φ : LT.Formula α) :
    (fIf c φ).Realize v ↔ c ∧ φ.Realize v := by
  unfold fIf; split_ifs with h <;> simp [h]

@[simp] theorem realize_fStartAcc : (fStartAcc (α := α)).Realize v ↔ ∃ q : A, TMStart q ∧ TMAcc q := by
  rw [fStartAcc]; h_unfold; rfl
@[simp] theorem realize_fStartSrc (τ : α) :
    (fStartSrc τ).Realize v ↔ ∃ q, TMStart q ∧ TMSrc (v τ) q := by
  rw [fStartSrc]; h_unfold; rfl
@[simp] theorem realize_fDstSrc (τ τ' : α) :
    (fDstSrc τ τ').Realize v ↔ ∃ q, TMDst (v τ) q ∧ TMSrc (v τ') q := by
  rw [fDstSrc]; h_unfold; rfl
@[simp] theorem realize_fDstAcc (τ : α) :
    (fDstAcc τ).Realize v ↔ ∃ q, TMDst (v τ) q ∧ TMAcc q := by
  rw [fDstAcc]; h_unfold; rfl
@[simp] theorem realize_fExMove (τ h : α) :
    (fExMove τ h).Realize v ↔ ∃ h', Move (v τ) (v h) h' := by
  rw [fExMove]; h_unfold; simp only [realize_fMove]; rfl

@[simp] theorem realize_fAllMin (x : Fin 5 → α) :
    (fAllMin x).Realize v ↔ AllMin (fun i => v (x i)) := by
  simp [fAllMin, AllMin]
@[simp] theorem realize_fTail2 (x : Fin 5 → α) :
    (fTail2 x).Realize v ↔ Tail2 (fun i => v (x i)) := by
  simp [fTail2, Tail2]
@[simp] theorem realize_fTail3 (x : Fin 5 → α) :
    (fTail3 x).Realize v ↔ Tail3 (fun i => v (x i)) := by
  simp [fTail3, Tail3]
@[simp] theorem realize_fClockT (p a : α) (y : Fin 5 → α) :
    (fClockT p a y).Realize v ↔ ClockT (v p) (v a) (fun i => v (y i)) := by
  simp [fClockT, ClockT]
@[simp] theorem realize_fEqT (x y : Fin 5 → α) :
    (fEqT x y).Realize v ↔ (fun i => v (x i)) = (fun i => v (y i)) := by
  simp [fEqT, funext_iff]
@[simp] theorem realize_fLexLt (x y : Fin 5 → α) :
    (fLexLt x y).Realize v ↔ toLex (fun i => v (x i)) < toLex (fun i => v (y i)) := by
  simp only [fLexLt, Formula.realize_iSup, Formula.realize_inf, Formula.realize_iInf, realize_ltF]
  show _ ↔ ∃ i, (∀ j, j < i → _) ∧ _
  refine exists_congr fun i => and_congr (forall_congr' fun j => ?_) Iff.rfl
  split_ifs with h <;> simp [h]
@[simp] theorem realize_fSlotOf (k : TK) (x : Fin 5 → α) (p a : α) :
    (fSlotOf k x p a).Realize v ↔ SlotOf k (fun i => v (x i)) (v p) (v a) := by
  unfold fSlotOf SlotOf; split_ifs <;> simp
@[simp] theorem realize_fNewBit (k : TK) (x : Fin 5 → α) (p a : α) :
    (fNewBit k x p a).Realize v ↔ NewBit k (fun i => v (x i)) (v p) (v a) := by
  unfold fNewBit NewBit; split_ifs <;> simp

@[simp] theorem realize_fTDom (k : TK) (x : Fin 5 → α) :
    (fTDom k x).Realize v ↔ TDom k (fun i => v (x i)) := by
  cases k <;> simp [fTDom, TDom, TMPosn, TMTr, TMWrite, TMRead, DescriptiveComplexity.relMap_sumInl]

@[simp] theorem realize_fIDom (i : IK) (x : Fin 5 → α) :
    (fIDom i x).Realize v ↔ IDom i (fun j => v (x j)) := by
  cases i <;> simp [fIDom, IDom, TMPosn, TMTr, DescriptiveComplexity.relMap_sumInl]

@[simp] theorem realize_fHDom (t : HT) (x : Fin 5 → α) :
    (fHDom t x).Realize v ↔ HDom t (fun j => v (x j)) := by
  cases t <;> simp [fHDom, HDom]

@[simp] theorem realize_fSrcR (k : TK) (x : Fin 5 → α) (t : HT) (y : Fin 5 → α) :
    (fSrcR k x t y).Realize v ↔ SrcR k (fun i => v (x i)) t (fun i => v (y i)) := by
  cases k <;> simp [fSrcR, SrcR]

@[simp] theorem realize_fDstR (k : TK) (x : Fin 5 → α) (t : HT) (y : Fin 5 → α) :
    (fDstR k x t y).Realize v ↔ DstR k (fun i => v (x i)) t (fun i => v (y i)) := by
  cases k <;> simp [fDstR, DstR]

@[simp] theorem realize_fResetR (k : TK) (x : Fin 5 → α) (t : HT) (y : Fin 5 → α) :
    (fResetR k x t y).Realize v ↔ ResetR k (fun i => v (x i)) t (fun i => v (y i)) := by
  cases k <;> simp [fResetR, ResetR, TMPosn, DescriptiveComplexity.relMap_sumInl]

end RealizeT

end Proof
