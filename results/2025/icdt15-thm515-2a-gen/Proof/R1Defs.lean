import Proof.R1Grid
import Proof.R2Defs

/-!
# Reduction 1: from the wide tiling to PHP – definitions

Coordinates are two copies `X_d`, `Y_d` of the digits (the bits of the column and
of the row of a cell). Relation symbols constrain cells: `T` (every cell), `C`
(the corner), `Bot` (the bottom row), `L`, `R` (the edge columns), `TL`, `TR`
(the ends of the top row), `H_k`, `HT_k` (horizontal neighbours, with carry `k`,
anywhere and on the top row), `V_k` (vertical neighbours), `F_x` (the cell of the
bottom row described by `x`), `G1_d`, `G2_{a,b}` (cells of the bottom row
described by no element). Values of the target are tiles with two flags `f`, `g`
recording that an accepting tile has been seen below in the column (`f`), and in
the columns to the left on the top row (`g`).
-/

set_option linter.unusedSectionVars false

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity

/-- The tags of Reduction 1. -/
inductive T1
  | cx | cy | sT | sC | sBot | sL | sR | sTL | sTR | sH | sHT | sV | sF | sG1 | sG2
  | v00 | v01 | v10 | v11
  deriving DecidableEq

instance : Fintype T1 := ⟨{.cx, .cy, .sT, .sC, .sBot, .sL, .sR, .sTL, .sTR, .sH, .sHT, .sV, .sF,
  .sG1, .sG2, .v00, .v01, .v10, .v11}, by intro x; cases x <;> simp⟩

instance : Nonempty T1 := ⟨.cx⟩

namespace T1

def sig : T1 → ℕ
  | sT | sC | sBot | sL | sR | sTL | sTR => 0
  | sG2 => 2
  | _ => 1

def isCrd : T1 → Bool
  | cx | cy => true
  | _ => false

def isSym1 : T1 → Bool
  | sT | sC | sBot | sL | sR | sTL | sTR | sF | sG1 | sG2 => true
  | _ => false

def isSym2 : T1 → Bool
  | sH | sHT | sV => true
  | _ => false

/-- The flags of a value tag. -/
def flags : T1 → Option (Bool × Bool)
  | v00 => some (false, false)
  | v01 => some (false, true)
  | v10 => some (true, false)
  | v11 => some (true, true)
  | _ => none

end T1

/-! ### Semantics -/

section Sem

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

def HasF (x : A) : Prop := WTHasFirst x
def LtW (x y : A) : Prop := WMLt WTLe x y
/-- The cell of `x` on the bottom row is a position. -/
def SegD (x : A) : Prop := ∀ y, WTLe y x ∧ HasF y → WTDig y

def Extra1 (t : T1) (w : Fin 2 → A) : Prop :=
  match t with
  | .cx | .cy | .sH | .sHT | .sV => WTDig (w 0)
  | .sF => HasF (w 0)
  | .sG1 => WTDig (w 0) ∧ ¬ HasF (w 0)
  | .sG2 => HasF (w 0) ∧ HasF (w 1) ∧ LtW (w 0) (w 1) ∧ WTDig (w 1)
  | .v00 | .v01 | .v10 | .v11 => WTTile (w 0)
  | _ => True

abbrev O1 (A : Type) := T1 × (Fin 2 → A)

def Valid1 (e : O1 A) : Prop := (∀ j : Fin 2, e.1.sig ≤ j → IsBot (e.2 j)) ∧ Extra1 e.1 e.2

/-- The bits of a binary-increment constraint with carry `k` at digit `d`. -/
def IncrB (k d : A) (b b' : Bool) : Prop :=
  (d = k → b = false ∧ b' = true) ∧ (LtW k d → b = true ∧ b' = false) ∧
    (d ≠ k ∧ ¬ LtW k d → b = b')

/-- The unary factor relations: symbol tag, symbol coordinates, axis is `X`, digit, bit. -/
def USem (t : T1) (w : Fin 2 → A) (isX : Prop) (d : A) (b : Bool) : Prop :=
  match t with
  | .sT => True
  | .sC => b = false
  | .sBot => isX ∨ b = false
  | .sL => ¬ isX ∨ b = false
  | .sR => ¬ isX ∨ b = true
  | .sTL => (isX ∧ b = false) ∨ (¬ isX ∧ b = true)
  | .sTR => b = true
  | .sF => (isX ∧ (b = true ↔ WTLe d (w 0) ∧ HasF d)) ∨ (¬ isX ∧ b = false)
  | .sG1 => (isX ∧ (d = w 0 → b = true)) ∨ (¬ isX ∧ b = false)
  | .sG2 => (isX ∧ (d = w 1 → b = true) ∧ (d = w 0 → b = false)) ∨ (¬ isX ∧ b = false)
  | _ => False

/-- The binary factor relations. -/
def BSem (t : T1) (w : Fin 2 → A) (isX : Prop) (d : A) (b b' : Bool) : Prop :=
  match t with
  | .sH => (isX ∧ IncrB (w 0) d b b') ∨ (¬ isX ∧ b = b')
  | .sHT => (isX ∧ IncrB (w 0) d b b') ∨ (¬ isX ∧ b = true ∧ b' = true)
  | .sV => (isX ∧ b = b') ∨ (¬ isX ∧ IncrB (w 0) d b b')
  | _ => False

/-- The unary facts of the target, at the tile `x` with flags `f`, `g`. -/
def F1Sem (t : T1) (w : Fin 2 → A) (x : A) (f g : Bool) : Prop :=
  match t with
  | .sT => True
  | .sC => WTStart x
  | .sBot => (f = true ↔ WTAcc x)
  | .sL => WTEdgeL x
  | .sR => WTEdgeR x
  | .sTL => g = f
  | .sTR => g = true
  | .sF => SegD (w 0) → WTFirst (w 0) x
  | .sG1 | .sG2 => WTBase x
  | _ => False

/-- The binary facts of the target. -/
def F2Sem (t : T1) (x : A) (f g : Bool) (y : A) (f' g' : Bool) : Prop :=
  match t with
  | .sH => WTHoriz x y
  | .sHT => WTHoriz x y ∧ (g' = true ↔ g = true ∨ f' = true)
  | .sV => WTVert x y ∧ (f' = true ↔ f = true ∨ WTAcc y)
  | _ => False

end Sem

/-! ### Formulas -/

section Formulas

variable {n : ℕ}

abbrev LW : Language := Language.wtile.sum Language.order

abbrev wS {k : ℕ} (R : Language.wtile.Relations k) : LW.Relations k := Sum.inl R

def wAtom1 {α : Type} (R : Language.wtile.Relations 1) (x : α) : LW.Formula α :=
  Relations.formula₁ (wS R) (Term.var x)
def wAtom2 {α : Type} (R : Language.wtile.Relations 2) (x y : α) : LW.Formula α :=
  Relations.formula₂ (wS R) (Term.var x) (Term.var y)

noncomputable def condW {α : Type} (c : Prop) [Decidable c] (φ : LW.Formula α) : LW.Formula α :=
  if c then φ else ⊥

/-- `b = true ↔ φ`. -/
def iffB {α : Type} (b : Bool) (φ : LW.Formula α) : LW.Formula α := if b then φ else ∼φ

noncomputable def hasFF {α : Type} (x : α) : LW.Formula α :=
  fo%[x] ∃ t, (wAtom2 wtFirst)⟨x, t⟩

noncomputable def ltWF {α : Type} (x y : α) : LW.Formula α :=
  wAtom2 wtLe x y ⊓ ∼(wAtom2 wtLe y x)

noncomputable def segDF {α : Type} (x : α) : LW.Formula α :=
  fo%[x] ∀ y, (wAtom2 wtLe)⟨y, x⟩ ∧ hasFF⟨y⟩ → (wAtom1 wtDig)⟨y⟩

noncomputable def eqW {α : Type} (x y : α) : LW.Formula α := Term.equal (Term.var x) (Term.var y)

/-- The linearity of the instance's order. -/
noncomputable def thetaF {α : Type} : LW.Formula α :=
  fo% (∀ x, (wAtom2 wtLe)⟨x, x⟩) ∧
    (∀ x, ∀ y, ∀ z, (wAtom2 wtLe)⟨x, y⟩ ∧ (wAtom2 wtLe)⟨y, z⟩ → (wAtom2 wtLe)⟨x, z⟩) ∧
    (∀ x, ∀ y, (wAtom2 wtLe)⟨x, y⟩ ∧ (wAtom2 wtLe)⟨y, x⟩ → x ≐ y) ∧
    (∀ x, ∀ y, (wAtom2 wtLe)⟨x, y⟩ ∨ (wAtom2 wtLe)⟨y, x⟩)

noncomputable def extraF1 (t : T1) (i : Fin n) : LW.Formula (Fin n × Fin 2) :=
  match t with
  | .cx | .cy | .sH | .sHT | .sV => wAtom1 wtDig (i, 0)
  | .sF => hasFF (i, 0)
  | .sG1 => wAtom1 wtDig (i, 0) ⊓ ∼(hasFF (i, 0))
  | .sG2 => hasFF (i, 0) ⊓ hasFF (i, 1) ⊓ ltWF (i, 0) (i, 1) ⊓ wAtom1 wtDig (i, 1)
  | .v00 | .v01 | .v10 | .v11 => wAtom1 wtTile (i, 0)
  | _ => ⊤

noncomputable def validF1 (t : T1) (i : Fin n) : LW.Formula (Fin n × Fin 2) :=
  (Formula.iInf fun j : Fin 2 => if t.sig ≤ j then botF (L := Language.wtile) (i, j) else ⊤) ⊓
    extraF1 t i

noncomputable def incrF (k d : Fin n × Fin 2) (b b' : Bool) : LW.Formula (Fin n × Fin 2) :=
  (eqW d k ⟹ condW (b = false ∧ b' = true) ⊤) ⊓ (ltWF k d ⟹ condW (b = true ∧ b' = false) ⊤) ⊓
    ((∼(eqW d k) ⊓ ∼(ltWF k d)) ⟹ condW (b = b') ⊤)

/-- The unary factor relation, symbol `0`, coordinate `1`. -/
noncomputable def uF (t tc : T1) (b : Bool) : LW.Formula (Fin 2 × Fin 2) :=
  let isX : LW.Formula (Fin 2 × Fin 2) := condW (tc = .cx) ⊤
  let bF (c : Bool) : LW.Formula (Fin 2 × Fin 2) := condW (b = c) ⊤
  match t with
  | .sT => ⊤
  | .sC => bF false
  | .sBot => isX ⊔ bF false
  | .sL => ∼isX ⊔ bF false
  | .sR => ∼isX ⊔ bF true
  | .sTL => (isX ⊓ bF false) ⊔ (∼isX ⊓ bF true)
  | .sTR => bF true
  | .sF => (isX ⊓ iffB b (wAtom2 wtLe (1, 0) (0, 0) ⊓ hasFF (1, 0))) ⊔ (∼isX ⊓ bF false)
  | .sG1 => (isX ⊓ (eqW (1, 0) (0, 0) ⟹ bF true)) ⊔ (∼isX ⊓ bF false)
  | .sG2 => (isX ⊓ (eqW (1, 0) (0, 1) ⟹ bF true) ⊓ (eqW (1, 0) (0, 0) ⟹ bF false)) ⊔
      (∼isX ⊓ bF false)
  | _ => ⊥

/-- The binary factor relation, symbol `0`, coordinate `1`. -/
noncomputable def bF2 (t tc : T1) (b b' : Bool) : LW.Formula (Fin 2 × Fin 2) :=
  let isX : LW.Formula (Fin 2 × Fin 2) := condW (tc = .cx) ⊤
  match t with
  | .sH => (isX ⊓ incrF (0, 0) (1, 0) b b') ⊔ (∼isX ⊓ condW (b = b') ⊤)
  | .sHT => (isX ⊓ incrF (0, 0) (1, 0) b b') ⊔ (∼isX ⊓ condW (b = true ∧ b' = true) ⊤)
  | .sV => (isX ⊓ condW (b = b') ⊤) ⊔ (∼isX ⊓ incrF (0, 0) (1, 0) b b')
  | _ => ⊥

/-- The unary facts of the target: symbol `0`, value `1`. -/
noncomputable def f1F (t : T1) (f g : Bool) : LW.Formula (Fin 2 × Fin 2) :=
  match t with
  | .sT => ⊤
  | .sC => wAtom1 wtStart (1, 0)
  | .sBot => iffB f (wAtom1 wtAcc (1, 0))
  | .sL => wAtom1 wtEdgeL (1, 0)
  | .sR => wAtom1 wtEdgeR (1, 0)
  | .sTL => condW (g = f) ⊤
  | .sTR => condW (g = true) ⊤
  | .sF => segDF (0, 0) ⟹ wAtom2 wtFirst (0, 0) (1, 0)
  | .sG1 | .sG2 => wAtom1 wtBase (1, 0)
  | _ => ⊥

/-- The binary facts of the target: symbol `0`, values `1`, `2`. -/
noncomputable def f2F (t : T1) (f g f' g' : Bool) : LW.Formula (Fin 3 × Fin 2) :=
  match t with
  | .sH => wAtom2 wtHoriz (1, 0) (2, 0)
  | .sHT => wAtom2 wtHoriz (1, 0) (2, 0) ⊓ condW (g' = true ↔ g = true ∨ f' = true) ⊤
  | .sV => wAtom2 wtVert (1, 0) (2, 0) ⊓ iffB f' (condW (f = true) ⊤ ⊔ wAtom1 wtAcc (2, 0))
  | _ => ⊥

end Formulas

/-- The interpretation of Reduction 1. -/
noncomputable def interp1 : FOInterpretation LW Language.php T1 2 where
  relFormula {n} R ts :=
    match n, R with
    | _, .crd => validF1 (ts 0) 0 ⊓ condW ((ts 0).isCrd = true) ⊤
    | _, .s1 => validF1 (ts 0) 0 ⊓ condW ((ts 0).isSym1 = true) ⊤
    | _, .s2 => validF1 (ts 0) 0 ⊓ condW ((ts 0).isSym2 = true) ⊤
    | _, .bv => validF1 (ts 0) 0 ⊓ condW ((ts 0).flags.isSome = true) ⊤
    | _, .u0 => validF1 (ts 0) 0 ⊓ validF1 (ts 1) 1 ⊓ condW ((ts 1).isCrd = true) (uF (ts 0) (ts 1) false)
    | _, .u1 => validF1 (ts 0) 0 ⊓ validF1 (ts 1) 1 ⊓ condW ((ts 1).isCrd = true) (uF (ts 0) (ts 1) true)
    | _, .b00 => validF1 (ts 0) 0 ⊓ validF1 (ts 1) 1 ⊓
        condW ((ts 1).isCrd = true) (bF2 (ts 0) (ts 1) false false)
    | _, .b01 => validF1 (ts 0) 0 ⊓ validF1 (ts 1) 1 ⊓
        condW ((ts 1).isCrd = true) (bF2 (ts 0) (ts 1) false true)
    | _, .b10 => validF1 (ts 0) 0 ⊓ validF1 (ts 1) 1 ⊓
        condW ((ts 1).isCrd = true) (bF2 (ts 0) (ts 1) true false)
    | _, .b11 => validF1 (ts 0) 0 ⊓ validF1 (ts 1) 1 ⊓
        condW ((ts 1).isCrd = true) (bF2 (ts 0) (ts 1) true true)
    | _, .f1 => thetaF ⊓ validF1 (ts 0) 0 ⊓ validF1 (ts 1) 1 ⊓
        match (ts 1).flags with
        | some (f, g) => f1F (ts 0) f g
        | none => ⊥
    | _, .f2 => thetaF ⊓ validF1 (ts 0) 0 ⊓ validF1 (ts 1) 1 ⊓ validF1 (ts 2) 2 ⊓
        match (ts 1).flags, (ts 2).flags with
        | some (f, g), some (f', g') => f2F (ts 0) f g f' g'
        | _, _ => ⊥

section Realize

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] {α : Type} (v : α → A)

theorem realize_condW (c : Prop) [Decidable c] (φ : LW.Formula α) :
    (condW c φ).Realize v ↔ c ∧ φ.Realize v := by
  unfold condW; split_ifs with h <;> simp [h]

theorem realize_iffB (b : Bool) (φ : LW.Formula α) : (iffB b φ).Realize v ↔ (b = true ↔ φ.Realize v) := by
  cases b <;> simp [iffB]

theorem realize_wAtom1 (R : Language.wtile.Relations 1) (x : α) :
    (wAtom1 R x).Realize v ↔ RelMap R ![v x] := by
  simp only [wAtom1, Formula.realize_rel₁, Term.realize_var]; rfl

theorem realize_wAtom2 (R : Language.wtile.Relations 2) (x y : α) :
    (wAtom2 R x y).Realize v ↔ RelMap R ![v x, v y] := by
  simp only [wAtom2, Formula.realize_rel₂, Term.realize_var]; rfl

theorem realize_eqW (x y : α) : (eqW x y).Realize v ↔ v x = v y := by simp [eqW]

theorem realize_hasFF (x : α) : (hasFF x).Realize v ↔ HasF (v x) := by
  simp only [hasFF, Formula.realize_iExs, realize_wAtom2, Sum.elim_inl, Sum.elim_inr,
    Spec.exists_fin1, Matrix.cons_val_zero]
  rfl

theorem realize_ltWF (x y : α) : (ltWF x y).Realize v ↔ LtW (v x) (v y) := by
  simp only [ltWF, Formula.realize_inf, Formula.realize_not, realize_wAtom2]; rfl

theorem realize_segDF (x : α) : (segDF x).Realize v ↔ SegD (v x) := by
  simp only [segDF, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
    realize_wAtom2, realize_wAtom1, realize_hasFF, Sum.elim_inl, Sum.elim_inr, Spec.forall_fin1,
    Matrix.cons_val_zero]
  rfl

theorem realize_thetaF : (thetaF (α := α)).Realize v ↔ IsLinOrd (WTLe (A := A)) := by
  simp only [thetaF, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_equal, Term.realize_var, realize_wAtom2, Sum.elim_inl,
    Sum.elim_inr, Spec.forall_fin1, Spec.forall_fin2, Spec.forall_fin3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, IsLinOrd]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun a b c hab hbc => h2 a b c ⟨hab, hbc⟩, fun a b hab hba => h3 a b ⟨hab, hba⟩, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun a b c ⟨hab, hbc⟩ => h2 a b c hab hbc, fun a b ⟨hab, hba⟩ => h3 a b hab hba, h4⟩

variable {n : ℕ} (w : Fin n × Fin 2 → A)

theorem realize_validF1 (t : T1) (i : Fin n) :
    (validF1 t i).Realize w ↔ Valid1 (t, fun j => w (i, j)) := by
  unfold validF1 Valid1
  rw [Formula.realize_inf, Formula.realize_iInf]
  apply and_congr
  · apply forall_congr'
    intro j
    split_ifs with h
    · simp [realize_botF, h]
    · simp [h]
  · cases t <;> simp only [extraF1, Extra1, Formula.realize_inf, Formula.realize_not,
      Formula.realize_top, realize_wAtom1, realize_hasFF, realize_ltWF, WTDig, WTTile, and_assoc]

theorem realize_incrF (k d : Fin n × Fin 2) (b b' : Bool) :
    (incrF k d b b').Realize w ↔ IncrB (w k) (w d) b b' := by
  simp only [incrF, IncrB, Formula.realize_inf, Formula.realize_imp, Formula.realize_not,
    realize_eqW, realize_ltWF, realize_condW, Formula.realize_top, and_true, ne_eq, and_assoc]

theorem realize_uF (t tc : T1) (b : Bool) (w : Fin 2 × Fin 2 → A) :
    (uF t tc b).Realize w ↔ USem t (fun j => w (0, j)) (tc = .cx) (w (1, 0)) b := by
  cases t <;> simp only [uF, USem, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    Formula.realize_imp, Formula.realize_top, Formula.realize_bot, realize_condW, realize_iffB,
    realize_wAtom2, realize_hasFF, realize_eqW, and_true, WTLe, and_assoc]

theorem realize_bF2 (t tc : T1) (b b' : Bool) (w : Fin 2 × Fin 2 → A) :
    (bF2 t tc b b').Realize w ↔ BSem t (fun j => w (0, j)) (tc = .cx) (w (1, 0)) b b' := by
  cases t <;> simp only [bF2, BSem, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    Formula.realize_top, Formula.realize_bot, realize_condW, realize_incrF, and_true]

theorem realize_f1F (t : T1) (f g : Bool) (w : Fin 2 × Fin 2 → A) :
    (f1F t f g).Realize w ↔ F1Sem t (fun j => w (0, j)) (w (1, 0)) f g := by
  cases t <;> simp only [f1F, F1Sem, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_top, Formula.realize_bot, realize_condW, realize_iffB, realize_wAtom1,
    realize_wAtom2, realize_segDF, and_true] <;> rfl

theorem realize_f2F (t : T1) (f g f' g' : Bool) (w : Fin 3 × Fin 2 → A) :
    (f2F t f g f' g').Realize w ↔ F2Sem t (w (1, 0)) f g (w (2, 0)) f' g' := by
  cases t <;> simp only [f2F, F2Sem, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_top, Formula.realize_bot, realize_condW, realize_iffB, realize_wAtom1,
    realize_wAtom2, and_true] <;> rfl

end Realize

section MapSem

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

theorem valid1_eta (x : O1 A) : Valid1 (x.1, fun j => x.2 j) ↔ Valid1 x := Iff.rfl

macro "r1simp" : tactic => `(tactic| simp only [Formula.realize_inf, Formula.realize_sup,
  Formula.realize_bot, Formula.realize_top, realize_validF1, realize_condW, realize_uF,
  realize_bF2, realize_f1F, realize_f2F, realize_thetaF] <;> try simp only [Matrix.cons_val_zero,
  Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, valid1_eta,
  and_true, true_and, and_false, false_and, or_false, false_or])

theorem rm1_crd (x : O1 A) :
    RelMap (M := interp1.Map A) pbCrd ![x] ↔ Valid1 x ∧ x.1.isCrd = true := by
  rw [FOInterpretation.relMap_map]
  change (validF1 x.1 0 ⊓ condW _ ⊤).Realize (fun q => ((![x] : Fin 1 → O1 A) q.1).2 q.2) ↔ _
  r1simp; rfl

theorem rm1_s1 (x : O1 A) :
    RelMap (M := interp1.Map A) pbS1 ![x] ↔ Valid1 x ∧ x.1.isSym1 = true := by
  rw [FOInterpretation.relMap_map]
  change (validF1 x.1 0 ⊓ condW _ ⊤).Realize (fun q => ((![x] : Fin 1 → O1 A) q.1).2 q.2) ↔ _
  r1simp; rfl

theorem rm1_s2 (x : O1 A) :
    RelMap (M := interp1.Map A) pbS2 ![x] ↔ Valid1 x ∧ x.1.isSym2 = true := by
  rw [FOInterpretation.relMap_map]
  change (validF1 x.1 0 ⊓ condW _ ⊤).Realize (fun q => ((![x] : Fin 1 → O1 A) q.1).2 q.2) ↔ _
  r1simp; rfl

theorem rm1_bv (x : O1 A) :
    RelMap (M := interp1.Map A) pbBv ![x] ↔ Valid1 x ∧ x.1.flags.isSome = true := by
  rw [FOInterpretation.relMap_map]
  change (validF1 x.1 0 ⊓ condW _ ⊤).Realize (fun q => ((![x] : Fin 1 → O1 A) q.1).2 q.2) ↔ _
  r1simp; rfl

theorem rm1_u (r c : O1 A) (b : Bool) :
    PU (A := interp1.Map A) r c b ↔
      Valid1 r ∧ Valid1 c ∧ c.1.isCrd = true ∧ USem r.1 r.2 (c.1 = .cx) (c.2 0) b := by
  cases b <;>
  · unfold PU
    rw [FOInterpretation.relMap_map]
    change (validF1 r.1 0 ⊓ validF1 c.1 1 ⊓ condW _ (uF r.1 c.1 _)).Realize
      (fun q => ((![r, c] : Fin 2 → O1 A) q.1).2 q.2) ↔ _
    r1simp
    simp only [and_assoc]
    rfl

theorem rm1_b (r c : O1 A) (b b' : Bool) :
    PB2 (A := interp1.Map A) r c b b' ↔
      Valid1 r ∧ Valid1 c ∧ c.1.isCrd = true ∧ BSem r.1 r.2 (c.1 = .cx) (c.2 0) b b' := by
  cases b <;> cases b' <;>
  · unfold PB2
    rw [FOInterpretation.relMap_map]
    change (validF1 r.1 0 ⊓ validF1 c.1 1 ⊓ condW _ (bF2 r.1 c.1 _ _)).Realize
      (fun q => ((![r, c] : Fin 2 → O1 A) q.1).2 q.2) ↔ _
    r1simp
    simp only [and_assoc]
    rfl

theorem rm1_f1 (r x : O1 A) :
    RelMap (M := interp1.Map A) pbF1 ![r, x] ↔ IsLinOrd (WTLe (A := A)) ∧ Valid1 r ∧ Valid1 x ∧
      ∃ f g, x.1.flags = some (f, g) ∧ F1Sem r.1 r.2 (x.2 0) f g := by
  rw [FOInterpretation.relMap_map]
  change (thetaF ⊓ validF1 r.1 0 ⊓ validF1 x.1 1 ⊓ (match x.1.flags with
        | some (f, g) => f1F r.1 f g
        | none => ⊥)).Realize (fun q => ((![r, x] : Fin 2 → O1 A) q.1).2 q.2) ↔ _
  rcases h : x.1.flags with _ | ⟨f, g⟩ <;> simp only [h] <;> r1simp <;> simp [and_assoc] <;> rfl

theorem rm1_f2 (r x y : O1 A) :
    RelMap (M := interp1.Map A) pbF2 ![r, x, y] ↔ IsLinOrd (WTLe (A := A)) ∧ Valid1 r ∧ Valid1 x ∧
      Valid1 y ∧ ∃ f g f' g', x.1.flags = some (f, g) ∧ y.1.flags = some (f', g') ∧
        F2Sem r.1 (x.2 0) f g (y.2 0) f' g' := by
  rw [FOInterpretation.relMap_map]
  change (thetaF ⊓ validF1 r.1 0 ⊓ validF1 x.1 1 ⊓ validF1 y.1 2 ⊓ (match x.1.flags, y.1.flags with
        | some (f, g), some (f', g') => f2F r.1 f g f' g'
        | _, _ => ⊥)).Realize (fun q => ((![r, x, y] : Fin 3 → O1 A) q.1).2 q.2) ↔ _
  rcases h : x.1.flags with _ | ⟨f, g⟩ <;> rcases h' : y.1.flags with _ | ⟨f', g'⟩ <;>
    simp only [h, h'] <;> r1simp <;> simp [and_assoc] <;> rfl

end MapSem

end Gen
