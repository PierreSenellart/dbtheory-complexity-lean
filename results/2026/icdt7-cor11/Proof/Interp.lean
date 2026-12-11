import Proof.Local
import DescriptiveComplexity.Problems.Knapsack.CountingHardness
import DescriptiveComplexity.Counting.Reduction
import DescriptiveComplexity.Padding

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The interpretation: a matrix built from a binary-weighted instance

From an instance of #Knapsack (items, bit positions, the bits of the weights and of the target,
a linear order `le`) and a linear order `≤` of its universe, a relativized interpretation of
dimension `1` builds the structure of `Spec.matrixLang` of the matrix of a row specification
`spec : Fin n → RowSpec` (see `Proof/Abstract.lean`), one tag per kind of element:

* `row r` for each row, `xcol`, `ycol`, `low` and `top` on the minimum of `≤` (one element
  each);
* `icol` on the items: the item columns;
* `ipos` on the bit positions of the instance, ordered by `le`: they carry the bits of the
  weights and of the target, shifted up by one place because of the position `low` below them,
  which gives `2N` and, with the bit `low`, `2N + 1`;
* `hi` on every element, ordered by `≤`: padding, so that the place value `H` of `top` is above
  every score;

all denominators being `1` (the bit `low`).
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

namespace Cor11

/-- The ordered expansion of the language of binary-weighted instances. -/
abbrev bwOrd : Language := Language.binWeights.sum Language.order

/-- The tags of the interpretation. -/
inductive Tg (n : ℕ) : Type
  | row (r : Fin n)
  | icol
  | xcol
  | ycol
  | low
  | ipos
  | hi
  | top
  deriving DecidableEq

namespace Tg

variable {n : ℕ}

/-- An encoding of the tags into a finite type. -/
def toSum : Tg n → Fin n ⊕ Fin 7
  | row r => .inl r
  | icol => .inr 0
  | xcol => .inr 1
  | ycol => .inr 2
  | low => .inr 3
  | ipos => .inr 4
  | hi => .inr 5
  | top => .inr 6

theorem toSum_injective : Function.Injective (toSum (n := n)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [toSum]

instance : Finite (Tg n) := Finite.of_injective _ toSum_injective

/-- The place of a tag in the order of the output. -/
def key : Tg n → ℕ
  | row r => r
  | icol => n
  | xcol => n + 1
  | ycol => n + 2
  | low => n + 3
  | ipos => n + 4
  | hi => n + 5
  | top => n + 6

theorem key_injective : Function.Injective (key (n := n)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [key] <;> omega

/-- The row tags. -/
def isRow : Tg n → Bool
  | row _ => true
  | _ => false

/-- The column tags. -/
def isCol : Tg n → Bool
  | icol | xcol | ycol => true
  | _ => false

/-- The position tags. -/
def isPos : Tg n → Bool
  | low | ipos | hi | top => true
  | _ => false

end Tg

open Tg

/-! ### Formula builders -/

/-- The item symbol in the ordered expansion. -/
abbrev itemSym : bwOrd.Relations 1 := Sum.inl bwItem
/-- The position symbol in the ordered expansion. -/
abbrev posnSym : bwOrd.Relations 1 := Sum.inl bwPosn
/-- The bit symbol in the ordered expansion. -/
abbrev bitSym : bwOrd.Relations 2 := Sum.inl bwBit
/-- The target symbol in the ordered expansion. -/
abbrev tgtSym : bwOrd.Relations 1 := Sum.inl bwTgt
/-- The order symbol of the instance in the ordered expansion. -/
abbrev bleSym : bwOrd.Relations 2 := Sum.inl bwLe

section Builders

variable {α : Type}

/-- `x` is an item. -/
def itemF (x : α) : bwOrd.Formula α :=
  Relations.formula₁ itemSym (Term.var x)

/-- `x` is a bit position. -/
def posnF (x : α) : bwOrd.Formula α :=
  Relations.formula₁ posnSym (Term.var x)

/-- The weight of `i` has bit `1` at `p`. -/
def bitF (i p : α) : bwOrd.Formula α :=
  Relations.formula₂ bitSym (Term.var i) (Term.var p)

/-- The target has bit `1` at `p`. -/
def tgtF (p : α) : bwOrd.Formula α :=
  Relations.formula₁ tgtSym (Term.var p)

/-- `le x y` in the instance. -/
def bleF (x y : α) : bwOrd.Formula α :=
  Relations.formula₂ bleSym (Term.var x) (Term.var y)

/-- `x ≤ y` in the linear order of the expansion. -/
def oleF (x y : α) : bwOrd.Formula α :=
  Relations.formula₂ (leSymb : bwOrd.Relations 2) (Term.var x) (Term.var y)

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_itemF {x : α} : (itemF x).Realize v ↔ BWItem (v x) := by
  rw [itemF, Formula.realize_rel₁]; exact Iff.rfl

@[simp] theorem realize_posnF {x : α} : (posnF x).Realize v ↔ BWPosn (v x) := by
  rw [posnF, Formula.realize_rel₁]; exact Iff.rfl

@[simp] theorem realize_bitF {i p : α} : (bitF i p).Realize v ↔ BWBit (v i) (v p) := by
  rw [bitF, Formula.realize_rel₂]; exact Iff.rfl

@[simp] theorem realize_tgtF {p : α} : (tgtF p).Realize v ↔ BWTgt (v p) := by
  rw [tgtF, Formula.realize_rel₁]; exact Iff.rfl

@[simp] theorem realize_bleF {x y : α} : (bleF x y).Realize v ↔ BWLe (v x) (v y) := by
  rw [bleF, Formula.realize_rel₂]; exact Iff.rfl

@[simp] theorem realize_oleF {x y : α} : (oleF x y).Realize v ↔ v x ≤ v y := by
  simp [oleF, Formula.realize_rel₂]

end Builders

/-! ### The interpretation -/

section Interp

variable {n : ℕ}

/-- The entry of a row in a column tag. -/
def entOf (s : RowSpec) : Tg n → Option Ent
  | icol => some s.item
  | xcol => some s.x
  | ycol => some s.y
  | _ => none

/-- The order inside a tag. -/
def withinF : Tg n → bwOrd.Formula (Fin 2 × Fin 1)
  | icol => oleF (0, 0) (1, 0)
  | ipos => bleF (0, 0) (1, 0)
  | hi => oleF (0, 0) (1, 0)
  | _ => ⊤

/-- The order of the output: by tag, then inside the tag. -/
def leTF (t₁ t₂ : Tg n) : bwOrd.Formula (Fin 2 × Fin 1) :=
  if key t₁ < key t₂ then ⊤ else if t₁ = t₂ then withinF t₁ else ⊥

/-- The bits of `2N`, for the column `c` and the position tag `p`. -/
def dblF (c p : Tg n) : bwOrd.Formula (Fin 3 × Fin 1) :=
  if c = icol ∧ p = ipos then bitF (1, 0) (2, 0)
  else if c = xcol ∧ p = ipos then tgtF (2, 0) else ⊥

/-- The bits of a magnitude. -/
def magF (m : Mag) (c p : Tg n) : bwOrd.Formula (Fin 3 × Fin 1) :=
  match m with
  | .zero => ⊥
  | .dbl => dblF c p
  | .dbl1 => if p = low then ⊤ else dblF c p
  | .big => if p = top then ⊤ else ⊥

/-- The bits of the numerators. -/
def numBitF (spec : Fin n → RowSpec) (t₁ t₂ t₃ : Tg n) : bwOrd.Formula (Fin 3 × Fin 1) :=
  match t₁ with
  | row r => match entOf (spec r) t₂ with
    | some e => magF e.mag t₂ t₃
    | none => ⊥
  | _ => ⊥

/-- The signs of the numerators. -/
def numNegF (spec : Fin n → RowSpec) (t₁ t₂ : Tg n) : bwOrd.Formula (Fin 2 × Fin 1) :=
  match t₁ with
  | row r => match entOf (spec r) t₂ with
    | some e => if e.neg then ⊤ else ⊥
    | none => ⊥
  | _ => ⊥

/-- The bits of the denominators: every denominator is `1`. -/
def denBitF (t₁ t₂ t₃ : Tg n) : bwOrd.Formula (Fin 3 × Fin 1) :=
  if t₁.isRow ∧ t₂.isCol ∧ t₃ = low then ⊤ else ⊥

/-- The domain of each tag. -/
noncomputable def domF : Tg n → bwOrd.Formula (Fin 1)
  | icol => itemF 0
  | ipos => posnF 0
  | hi => ⊤
  | _ => botF 0

/-- **The interpretation** of the matrix of a row specification, `sel` marking the selected
rows. -/
noncomputable def interp (n : ℕ) (spec : Fin n → RowSpec) (sel : Fin n → Bool) :
    RelFOInterpretation bwOrd Spec.matrixLang (Tg n) 1 where
  relFormula {k} R :=
    match k, R with
    | _, .row => fun t => if (t 0).isRow then ⊤ else ⊥
    | _, .col => fun t => if (t 0).isCol then ⊤ else ⊥
    | _, .pos => fun t => if (t 0).isPos then ⊤ else ⊥
    | _, .sel => fun t => match t 0 with
      | row r => if sel r then ⊤ else ⊥
      | _ => ⊥
    | _, .le => fun t => leTF (t 0) (t 1)
    | _, .numNeg => fun t => numNegF spec (t 0) (t 1)
    | _, .denNeg => fun _ => ⊥
    | _, .numBit => fun t => numBitF spec (t 0) (t 1) (t 2)
    | _, .denBit => fun t => denBitF (t 0) (t 1) (t 2)
  domFormula := domF

end Interp

end Cor11
