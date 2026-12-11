import Proof.ESteps

/-!
# The language of the error automaton, described

`Proof.ESem es` describes the words `x` such that `▷ x` is accepted by the error
automaton (when the order of the instance is linear), as a union of patterns: a
row boundary not followed by a cell; a row not starting at address `0`; a last row
without an accepting tile; a malformed block; a row not ending at the last
address; an edge error; an increment error; a horizontal error; a bottom-row error.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {A : Type} [Language.wtile.Structure A]

open Classical

section Defs

variable (es : List A)

/-- No marker of the block is an accepting tile. -/
def NoAcc (β : A → Bool × Bool) : Prop := ∀ a, (β a).2 = true → ¬WTAcc a

/-- A last row without accepting tile, read from its first block on: blocks
separated by cell delimiters, then `◁`. -/
inductive LastW : List Lt → Prop
  | stop (β : A → Bool × Bool) : NoAcc β → LastW (blkw es β ++ [.stop])
  | more (β : A → Bool × Bool) (w : List Lt) : NoAcc β → LastW w → LastW (blkw es β ++ .cel :: w)

/-- What can follow a row boundary (`▷` or `#`) and be an error. -/
def HSem (w : List Lt) : Prop :=
  (∃ y, y ≠ .cel ∧ w = [y]) ∨
    (∃ β, (∃ a, WTDig a ∧ (β a).1 = true) ∧ w = .cel :: blkw es β) ∨
    (∃ w', LastW es w' ∧ w = .cel :: w')

/-- The carry into digit `j` of the increment of the address of `β`. -/
noncomputable def Carry (β : A → Bool × Bool) (j : A) : Bool :=
  decide (∀ a, WTDig a → WLt j a → (β a).1 = true)

/-- The address of `β'` is not the increment of that of `β`, at digit `j`. -/
def IncrBad (β β' : A → Bool × Bool) : Prop :=
  ∃ j, WTDig j ∧ (β' j).1 ≠ ((β j).1 ^^ Carry β j)

/-- A bottom-row error in a block. -/
def FirstBad (β : A → Bool × Bool) : Prop :=
  ((∀ a, WTDig a → (β a).1 = false) ∧ ∃ a, (β a).2 = true ∧ ¬WTStart a) ∨
  (∃ x, (∃ t, WTFirst x t) ∧ (∀ a, (WTDig a ∧ (β a).1 = true) ↔ (WTLe a x ∧ ∃ t, WTFirst a t)) ∧
    ∃ a, (β a).2 = true ∧ ¬WTFirst x a) ∨
  ((∃ y, (WTDig y ∧ (β y).1 = true) ∧ (¬(∃ t, WTFirst y t) ∨
      ∃ z, WLt z y ∧ (∃ t, WTFirst z t) ∧ ¬(WTDig z ∧ (β z).1 = true))) ∧
    ∃ a, (β a).2 = true ∧ ¬WTBase a)

/-- What can follow a cell delimiter and be an error. -/
def CSem (w : List Lt) : Prop :=
  (∃ k, k < es.length ∧ ∃ β y, ¬y.isBl ∧ w = blkw (es.take k) β ++ [y]) ∨
  (∃ β, ((∀ a, (β a).2 = false) ∨ ∃ a, (β a).2 = true ∧ ¬WTTile a) ∧ w = blkw es β) ∨
  (∃ β b m, w = blkw es β ++ [.bl b m]) ∨
  (∃ β y, (y = .sep ∨ y = .stop) ∧ (∃ a, WTDig a ∧ (β a).1 = false) ∧ w = blkw es β ++ [y]) ∨
  (∃ β, (∀ a, WTDig a → (β a).1 = false) ∧ (∃ a, (β a).2 = true ∧ ¬WTEdgeL a) ∧ w = blkw es β) ∨
  (∃ β, (∀ a, WTDig a → (β a).1 = true) ∧ (∃ a, (β a).2 = true ∧ ¬WTEdgeR a) ∧ w = blkw es β) ∨
  (∃ β β', IncrBad β β' ∧ w = blkw es β ++ .cel :: blkw es β') ∨
  (∃ β, (∀ a, WTDig a → (β a).1 = true) ∧ w = blkw es β ++ [.cel]) ∨
  (∃ β β', (∃ t e, (β t).2 = true ∧ (β' e).2 = true ∧ ¬WTHoriz t e) ∧
    w = blkw es β ++ .cel :: blkw es β')

/-- Errors found after skipping a prefix. -/
def FSem (w : List Lt) : Prop :=
  ∃ y z, w = y ++ z ∧ ((∃ z', HSem es z' ∧ z = .sep :: z') ∨ (∃ z', CSem es z' ∧ z = .cel :: z'))

/-- Errors in the bottom row. -/
def FRSem (w : List Lt) : Prop :=
  ∃ y β, (∀ a ∈ y, a ≠ .sep) ∧ FirstBad β ∧ w = y ++ .cel :: blkw es β

/-- **The errors**: `▷ x` is accepted by the error automaton iff `ESem es x`. -/
def ESem (w : List Lt) : Prop := HSem es w ∨ FSem es w ∨ FRSem es w

end Defs

/-! ### What the scanners compute, on a whole block -/

section Folds

variable [LinearOrder A] {es : List A} (hes : IsEs es) (va : Fin 2 → A) (x : A)
  (β β' : A → Bool × Bool)
include hes

theorem fin_rz : eFinB .rz (foldU (eU .rz va x) es β (eInit0 .rz)) = true ↔
    ∃ a, WTDig a ∧ (β a).1 = true := by
  simp only [eFinB, fold_or (eU_rz va x), eInit0]
  simp [hes.mem, and_comm]

theorem fin_lr : foldU (eU .lr va x) es β (eInit0 .lr) 0 = false ↔ NoAcc β := by
  simp only [fold_or (eU_lr va x), eInit0, NoAcc]
  simp [hes.mem]

theorem fin_sl : eFinB .sl (foldU (eU .sl va x) es β (eInit0 .sl)) = true ↔
    ((∀ a, (β a).2 = false) ∨ ∃ a, (β a).2 = true ∧ ¬WTTile a) := by
  simp only [eFinB, fold_or (eU_sl0 va x), fold_or (eU_sl1 va x), eInit0]
  simp [hes.mem]

theorem fin_re : foldU (eU .re va x) es β (eInit0 .re) 0 = false ↔
    ∃ a, WTDig a ∧ (β a).1 = false := by
  simp only [fold_and (eU_re va x), eInit0]
  simp [hes.mem]

theorem fin_el : eFinB .el (foldU (eU .el va x) es β (eInit0 .el)) = true ↔
    (∀ a, WTDig a → (β a).1 = false) ∧ ∃ a, (β a).2 = true ∧ ¬WTEdgeL a := by
  simp only [eFinB, fold_and (eU_el0 va x), fold_or (eU_el1 va x), eInit0]
  simp [hes.mem]

theorem fin_er : eFinB .er (foldU (eU .er va x) es β (eInit0 .er)) = true ↔
    (∀ a, WTDig a → (β a).1 = true) ∧ ∃ a, (β a).2 = true ∧ ¬WTEdgeR a := by
  simp only [eFinB, fold_and (eU_er0 va x), fold_or (eU_er1 va x), eInit0]
  simp [hes.mem]

theorem fin_io : foldU (eU .io va x) es β (eInit0 .io) 0 = true ↔
    ∀ a, WTDig a → (β a).1 = true := by
  simp only [fold_and (eU_io va x), eInit0]
  simp [hes.mem]

theorem fin_hx : foldU (eU .hx va x) es β (eInit0 .hx) 0 = true ↔ (β x).2 = true := by
  simp only [fold_or (eU_hx va x), eInit0]
  simp [hes.mem]

theorem fin_hy : eFinB .hy (foldU (eU .hy va x) es β' (eInit0 .hy)) = true ↔
    ∃ e, (β' e).2 = true ∧ ¬WTHoriz x e := by
  simp only [eFinB, fold_or (eU_hy va x), eInit0]
  simp [hes.mem]

theorem fin_f0 : eFinB .f0 (foldU (eU .f0 va x) es β (eInit0 .f0)) = true ↔
    (∀ a, WTDig a → (β a).1 = false) ∧ ∃ a, (β a).2 = true ∧ ¬WTStart a := by
  simp only [eFinB, fold_and (eU_f00 va x), fold_or (eU_f01 va x), eInit0]
  simp [hes.mem]

theorem fin_fa : eFinB .fa (foldU (eU .fa va x) es β (eInit0 .fa)) = true ↔
    (∀ a, (WTDig a ∧ (β a).1 = true) ↔ (WTLe a x ∧ ∃ t, WTFirst a t)) ∧
      ∃ a, (β a).2 = true ∧ ¬WTFirst x a := by
  simp only [eFinB, fold_and (eU_fa0 va x), fold_or (eU_fa1 va x), eInit0]
  simp [hes.mem]

theorem fin_fb : eFinB .fb (foldU (eU .fb va x) es β (eInit0 .fb)) = true ↔
    (∃ y, (WTDig y ∧ (β y).1 = true) ∧ (¬(∃ t, WTFirst y t) ∨
      ∃ z, WLt z y ∧ (∃ t, WTFirst z t) ∧ ¬(WTDig z ∧ (β z).1 = true))) ∧
    ∃ a, (β a).2 = true ∧ ¬WTBase a := by
  simp only [eFinB, fold_fb1 va x es hes.sorted, fold_or (eU_fb2 va x), eInit0]
  simp [hes.mem]

theorem fin_ix_iy : eFinB .iy (foldU (eU .iy va x) es β'
      (ixToIy (foldU (eU .ix va x) es β (eInit0 .ix)))) = true ↔
    (β' x).1 ≠ ((β x).1 ^^ Carry β x) := by
  simp only [eFinB, fold_iy3 va x es hes.nodup, ixToIy]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [fold_set (eU_ix0 va x) hes.nodup, fold_ix1 va x es hes.sorted]
  simp only [eInit0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  simp [hes.mem, Carry]

end Folds

end Proof
