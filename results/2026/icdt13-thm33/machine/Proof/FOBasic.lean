import Proof.Writer
import Proof.Machine

/-!
# Basic FO(TC) macros over word structures
-/

namespace Proof

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Operator

/-- The ordered language of word structures. -/
abbrev Lw := Ordered.language wordLang

/-- FO(TC) formulas over word structures, without relation variables. -/
abbrev Fm (α : Type) := Operator.Formula Lw TC.shape [] α

/-- The bit relation symbol. -/
def bitSym : Lw.Relations 1 := Sum.inl WRel.bit

variable {α β : Type}

/-- Truth of a formula in an ordered word structure. -/
def Rl (M : Ordered.Structure wordLang) (φ : Fm α) (v : α → Fin M.size) : Prop :=
  φ.Realize (M := Fin M.size) TC.interpretation RelEnv.empty v

/-- The bit at a position, as a proposition. -/
def bitOf (M : Ordered.Structure wordLang) (x : Fin M.size) : Prop :=
  Structure.RelMap (L := wordLang) WRel.bit ![x]

open Classical in
/-- The bit at a position. -/
noncomputable def bitB (M : Ordered.Structure wordLang) (x : Fin M.size) : Bool :=
  decide (bitOf M x)

/-! ### Atomic formulas and connectives -/

def fBit (x : α) : Fm α := .ofFO (Relations.formula₁ bitSym (Term.var x))
def fEq (x y : α) : Fm α := .ofFO ((Term.var x).equal (Term.var y))
def fLe (x y : α) : Fm α := .ofFO (Ordered.le wordLang (Term.var x) (Term.var y))
def fZero (x : α) : Fm α := .ofFO ((Term.var x).equal (Ordered.zero wordLang))
def fMax (x : α) : Fm α := .ofFO ((Term.var x).equal (Ordered.max wordLang))
def fTrue : Fm α := .ofFO ⊤
def fFalse : Fm α := .ofFO ⊥
def fConst (b : Bool) : Fm α := if b then fTrue else fFalse
def fAnd (φ ψ : Fm α) : Fm α := .conj φ ψ
def fOr (φ ψ : Fm α) : Fm α := Formula.disj φ ψ
def fNot (φ : Fm α) : Fm α := .neg φ
def fImp (φ ψ : Fm α) : Fm α := fOr (fNot φ) ψ
def fIff (φ ψ : Fm α) : Fm α := fAnd (fImp φ ψ) (fImp ψ φ)
def fEx (φ : Fm (Option α)) : Fm α := .ex φ
def fAll (φ : Fm (Option α)) : Fm α := Formula.all φ
def fLt (x y : α) : Fm α := fAnd (fLe x y) (fNot (fEq x y))

/-- A finite disjunction. -/
def fBigOr {β : Type} (l : List β) (f : β → Fm α) : Fm α :=
  l.foldr (fun b φ => fOr (f b) φ) fFalse

/-- A finite conjunction. -/
def fBigAnd {β : Type} (l : List β) (f : β → Fm α) : Fm α :=
  l.foldr (fun b φ => fAnd (f b) φ) fTrue

section Semantics

variable (M : Ordered.Structure wordLang) (v : α → Fin M.size)

@[simp] theorem rl_bit (x : α) : Rl M (fBit x) v ↔ bitOf M (v x) := by
  simp only [Rl, fBit, Formula.realize_ofFO, Formula.realize_rel₁, Term.realize_var]
  rfl

@[simp] theorem rl_eq (x y : α) : Rl M (fEq x y) v ↔ v x = v y := by
  simp [Rl, fEq, Formula.realize_ofFO, Formula.realize_equal]

@[simp] theorem rl_le (x y : α) : Rl M (fLe x y) v ↔ v x ≤ v y := by
  simp [Rl, fLe, Formula.realize_ofFO, Ordered.realize_le]

@[simp] theorem rl_zero (x : α) : Rl M (fZero x) v ↔ (v x).val = 0 := by
  simp only [Rl, fZero, Formula.realize_ofFO, Formula.realize_equal, Term.realize_var]
  constructor
  · intro h; rw [h]; exact Ordered.realize_zero_val v
  · intro h; exact Fin.ext (by rw [h, Ordered.realize_zero_val v])

@[simp] theorem rl_max (x : α) : Rl M (fMax x) v ↔ (v x).val = M.size - 1 := by
  simp only [Rl, fMax, Formula.realize_ofFO, Formula.realize_equal, Term.realize_var]
  constructor
  · intro h; rw [h]; exact Ordered.realize_max_val v
  · intro h; exact Fin.ext (by rw [h, Ordered.realize_max_val v])

@[simp] theorem rl_true : Rl M (fTrue : Fm α) v := by
  simp [Rl, fTrue, Formula.realize_ofFO]

@[simp] theorem rl_false : ¬ Rl M (fFalse : Fm α) v := by
  simp [Rl, fFalse, Formula.realize_ofFO]

@[simp] theorem rl_const (b : Bool) : Rl M (fConst b : Fm α) v ↔ b = true := by
  cases b <;> simp [fConst]

@[simp] theorem rl_and (φ ψ : Fm α) : Rl M (fAnd φ ψ) v ↔ Rl M φ v ∧ Rl M ψ v := Iff.rfl

@[simp] theorem rl_or (φ ψ : Fm α) : Rl M (fOr φ ψ) v ↔ Rl M φ v ∨ Rl M ψ v := by
  simp [Rl, fOr]

@[simp] theorem rl_not (φ : Fm α) : Rl M (fNot φ) v ↔ ¬ Rl M φ v := Iff.rfl

@[simp] theorem rl_imp (φ ψ : Fm α) : Rl M (fImp φ ψ) v ↔ (Rl M φ v → Rl M ψ v) := by
  simp [fImp, imp_iff_not_or]

@[simp] theorem rl_iff (φ ψ : Fm α) : Rl M (fIff φ ψ) v ↔ (Rl M φ v ↔ Rl M ψ v) := by
  simp [fIff, iff_iff_implies_and_implies]

@[simp] theorem rl_ex (φ : Fm (Option α)) :
    Rl M (fEx φ) v ↔ ∃ a, Rl M φ (fun o => Option.elim o a v) := Iff.rfl

@[simp] theorem rl_all (φ : Fm (Option α)) :
    Rl M (fAll φ) v ↔ ∀ a, Rl M φ (fun o => Option.elim o a v) := by
  simp [Rl, fAll]

@[simp] theorem rl_lt (x y : α) : Rl M (fLt x y) v ↔ v x < v y := by
  simp [fLt, lt_iff_le_and_ne]

@[simp] theorem rl_bigOr {β : Type} (l : List β) (f : β → Fm α) :
    Rl M (fBigOr l f) v ↔ ∃ b ∈ l, Rl M (f b) v := by
  induction l with
  | nil => simp [fBigOr]
  | cons b l ih => simp only [fBigOr, List.foldr_cons] at ih ⊢; simp [ih]

@[simp] theorem rl_bigAnd {β : Type} (l : List β) (f : β → Fm α) :
    Rl M (fBigAnd l f) v ↔ ∀ b ∈ l, Rl M (f b) v := by
  induction l with
  | nil => simp [fBigAnd]
  | cons b l ih => simp only [fBigAnd, List.foldr_cons] at ih ⊢; simp [ih]

theorem rl_relabel (φ : Fm α) (f : α → β) (v : β → Fin M.size) :
    Rl M (φ.relabel f) v ↔ Rl M φ (v ∘ f) :=
  Formula.realize_relabel _ φ f _ v

end Semantics

/-! ### Successor and numeric constants -/

/-- `y = x + 1`. -/
def fSucc (x y : α) : Fm α :=
  fAnd (fLt x y) (fNot (fEx (fAnd (fLt (some x) none) (fLt none (some y)))))

/-- The value of `x` is `n`. -/
def fIsConst : ℕ → {α : Type} → α → Fm α
  | 0, _, x => fZero x
  | n + 1, _, x => fEx (fAnd (fIsConst n none) (fSucc none (some x)))

/-- The value of `x` is `size - 1 - n`. -/
def fIsTop : ℕ → {α : Type} → α → Fm α
  | 0, _, x => fMax x
  | n + 1, _, x => fEx (fAnd (fIsTop n none) (fSucc (some x) none))

section Numeric

variable (M : Ordered.Structure wordLang) (v : α → Fin M.size)

@[simp] theorem rl_succ (x y : α) : Rl M (fSucc x y) v ↔ (v y).val = (v x).val + 1 := by
  simp only [fSucc, rl_and, rl_lt, rl_not, rl_ex, Option.elim]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 ⟨⟨(v x).val + 1, by omega⟩, Fin.mk_lt_mk.mpr (by omega),
      Fin.lt_def.mpr (by simp only; have := Fin.lt_def.mp h1; omega)⟩
  · intro h
    refine ⟨Fin.lt_def.mpr (by omega), ?_⟩
    rintro ⟨a, h1, h2⟩
    have := Fin.lt_def.mp h1; have := Fin.lt_def.mp h2; omega

@[simp] theorem rl_isConst (n : ℕ) : ∀ {α : Type} (v : α → Fin M.size) (x : α),
    Rl M (fIsConst n x) v ↔ (v x).val = n := by
  induction n with
  | zero => intro α v x; simp [fIsConst]
  | succ n ih =>
    intro α v x
    simp only [fIsConst, rl_ex, rl_and, ih, rl_succ, Option.elim]
    constructor
    · rintro ⟨a, h1, h2⟩; omega
    · intro h
      exact ⟨⟨n, by have := (v x).isLt; omega⟩, rfl, by simp only; omega⟩

@[simp] theorem rl_isTop (n : ℕ) : ∀ {α : Type} (v : α → Fin M.size) (x : α),
    Rl M (fIsTop n x) v ↔ (v x).val + n + 1 = M.size := by
  induction n with
  | zero => intro α v x; simp only [fIsTop, rl_max]; have := (v x).isLt; omega
  | succ n ih =>
    intro α v x
    simp only [fIsTop, rl_ex, rl_and, ih, rl_succ, Option.elim]
    constructor
    · rintro ⟨a, h1, h2⟩; omega
    · intro h
      exact ⟨⟨(v x).val + 1, by omega⟩, by simp only; omega, rfl⟩

end Numeric

end Proof

namespace Proof

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Operator

/-- The relabeling used by `exFin`: the last index becomes the new bound variable. -/
def exFinMap {α : Type} (k : ℕ) : α ⊕ Fin (k + 1) → Option (α ⊕ Fin k)
  | .inl a => some (.inl a)
  | .inr i => if h : i.val < k then some (.inr ⟨i.val, h⟩) else none

/-- Existential quantification over a block of `k` variables. -/
def exFin : (k : ℕ) → {α : Type} → Fm (α ⊕ Fin k) → Fm α
  | 0, _, φ => φ.relabel (Sum.elim id Fin.elim0)
  | k + 1, _, φ => exFin k (fEx (φ.relabel (exFinMap k)))

theorem rl_exFin (M : Ordered.Structure wordLang) (k : ℕ) : ∀ {α : Type} (φ : Fm (α ⊕ Fin k))
    (v : α → Fin M.size), Rl M (exFin k φ) v ↔ ∃ u : Fin k → Fin M.size, Rl M φ (Sum.elim v u) := by
  induction k with
  | zero =>
    intro α φ v
    simp only [exFin, rl_relabel]
    constructor
    · intro h; refine ⟨Fin.elim0, ?_⟩
      convert h using 2; funext x; rcases x with a | i; rfl; exact i.elim0
    · rintro ⟨u, hu⟩; convert hu using 2; funext x; rcases x with a | i; rfl; exact i.elim0
  | succ k ih =>
    intro α φ v
    simp only [exFin, ih, rl_ex, rl_relabel]
    have key : ∀ (u : Fin k → Fin M.size) (a : Fin M.size),
        (fun o => Option.elim o a (Sum.elim v u)) ∘ exFinMap k = Sum.elim v (Fin.snoc u a) := by
      intro u a; funext x
      rcases x with b | i
      · rfl
      · simp only [Function.comp_apply, exFinMap, Sum.elim_inr]
        split
        · rename_i h
          simp only [Option.elim]
          simp [Fin.snoc, h]; rfl
        · rename_i h
          simp only [Option.elim]
          have : i = Fin.last k := Fin.ext (by have := i.isLt; simp; omega)
          rw [this, Fin.snoc_last]
    constructor
    · rintro ⟨u, a, h⟩; rw [key] at h; exact ⟨_, h⟩
    · rintro ⟨u, h⟩
      refine ⟨Fin.init u, u (Fin.last k), ?_⟩
      rw [key, Fin.snoc_init_self]; exact h

end Proof
