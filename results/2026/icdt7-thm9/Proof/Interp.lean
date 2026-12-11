import Spec
import DescriptiveComplexity.Problems.Knapsack.CountingHardness
import DescriptiveComplexity.Padding

/-!
# The interpretation of a subset-sum instance as a two-row matrix

From a `binWeights` structure (items with binary weights, a binary target), we build a
`Spec.L` structure (a two-row matrix, its entries written in binary). The output universe is
made of ten tagged copies of (subsets of) the input universe:

* columns: `itm` (one per item), `pad1`, `pad2` (one per element each: `2 |A|` padding
  columns), `tgt` (one column, carried by the minimum);
* bit positions: `u` (one position of rank `0`, carried by the minimum), `hi` (one per bit
  position of the input, ordered by the input order), and `e1`, …, `e4` (one per element
  each, used to reach high ranks).

The entries are (with `r₂ ≤ r₃ ≤ r₄` the ranks of the minima of `e2`, `e3`, `e4`):

* item `a`: first row `2 w(a)`, second row `-1 / 2 ^ r₄`;
* padding column: first row `1 / 2 ^ r₂`, second row `0`;
* target column: first row `-1 / 2 ^ r₃`, second row `2 T`.
-/

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ThmNine

/-- The tags of the interpretation. -/
inductive Tg
  | itm | pad1 | pad2 | tgt | u | hi | e1 | e2 | e3 | e4
  deriving DecidableEq

instance : Fintype Tg where
  elems := {.itm, .pad1, .pad2, .tgt, .u, .hi, .e1, .e2, .e3, .e4}
  complete := by intro t; cases t <;> decide

/-- The position of a tag in the output order. -/
def Tg.idx : Tg → ℕ
  | .itm => 0 | .pad1 => 1 | .pad2 => 2 | .tgt => 3 | .u => 4 | .hi => 5
  | .e1 => 6 | .e2 => 7 | .e3 => 8 | .e4 => 9

theorem Tg.idx_injective : Function.Injective Tg.idx := by
  intro a b h; cases a <;> cases b <;> simp_all [Tg.idx]

/-- Column tags. -/
def Tg.IsCol (t : Tg) : Prop := t.idx < 4

instance (t : Tg) : Decidable t.IsCol := inferInstanceAs (Decidable (t.idx < 4))

/-- The source vocabulary, with the order. -/
abbrev SL : Language := Language.binWeights.sum Language.order

abbrev itemS : SL.Relations 1 := Sum.inl bwItem
abbrev posnS : SL.Relations 1 := Sum.inl bwPosn
abbrev bitS : SL.Relations 2 := Sum.inl bwBit
abbrev tgtS : SL.Relations 1 := Sum.inl bwTgt
abbrev bleS : SL.Relations 2 := Sum.inl bwLe

section Builders

variable {α : Type}

def itemF (x : α) : SL.Formula α := Relations.formula₁ itemS (Term.var x)
def posnF (x : α) : SL.Formula α := Relations.formula₁ posnS (Term.var x)
def tgtF (x : α) : SL.Formula α := Relations.formula₁ tgtS (Term.var x)
def bitF (x y : α) : SL.Formula α := Relations.formula₂ bitS (Term.var x) (Term.var y)
def bleF (x y : α) : SL.Formula α := Relations.formula₂ bleS (Term.var x) (Term.var y)
def oleF (x y : α) : SL.Formula α := Relations.formula₂ leSymb (Term.var x) (Term.var y)

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_itemF {x : α} : (itemF x).Realize v ↔ BWItem (v x) := by
  rw [itemF, Formula.realize_rel₁]; exact Iff.rfl
@[simp] theorem realize_posnF {x : α} : (posnF x).Realize v ↔ BWPosn (v x) := by
  rw [posnF, Formula.realize_rel₁]; exact Iff.rfl
@[simp] theorem realize_tgtF {x : α} : (tgtF x).Realize v ↔ BWTgt (v x) := by
  rw [tgtF, Formula.realize_rel₁]; exact Iff.rfl
@[simp] theorem realize_bitF {x y : α} : (bitF x y).Realize v ↔ BWBit (v x) (v y) := by
  rw [bitF, Formula.realize_rel₂]; exact Iff.rfl
@[simp] theorem realize_bleF {x y : α} : (bleF x y).Realize v ↔ BWLe (v x) (v y) := by
  rw [bleF, Formula.realize_rel₂]; exact Iff.rfl
@[simp] theorem realize_oleF {x y : α} : (oleF x y).Realize v ↔ v x ≤ v y := by
  simp [oleF, Formula.realize_rel₂]

end Builders

/-! ### The semantic shape of the output relations -/

section Shape

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A]

/-- The domain of a tag. -/
@[reducible] def DomP (t : Tg) (a : A) : Prop :=
  match t with
  | .itm => BWItem a
  | .tgt => IsBot a
  | .u => IsBot a
  | .hi => BWPosn a
  | _ => True

/-- The order of the output. -/
def LeP (t t' : Tg) (a a' : A) : Prop :=
  t.idx < t'.idx ∨ (t = t' ∧ if t = .hi then BWLe a a' else a ≤ a')

def Num1P (t t' : Tg) (a a' : A) : Prop :=
  match t, t' with
  | .itm, .hi => BWBit a a'
  | .pad1, .u => True
  | .pad2, .u => True
  | .tgt, .u => True
  | _, _ => False

def Den1P (t t' : Tg) (_a a' : A) : Prop :=
  match t, t' with
  | .itm, .u => True
  | .pad1, .e2 => IsBot a'
  | .pad2, .e2 => IsBot a'
  | .tgt, .e3 => IsBot a'
  | _, _ => False

def Num2P (t t' : Tg) (_a a' : A) : Prop :=
  match t, t' with
  | .itm, .u => True
  | .tgt, .hi => BWTgt a'
  | _, _ => False

def Den2P (t t' : Tg) (_a a' : A) : Prop :=
  match t, t' with
  | .itm, .e4 => IsBot a'
  | .pad1, .u => True
  | .pad2, .u => True
  | .tgt, .u => True
  | _, _ => False

end Shape

/-! ### The formulas -/

/-- The first argument of a binary relation formula. -/
abbrev vx : Fin 2 × Fin 1 := (0, 0)
/-- The second argument of a binary relation formula. -/
abbrev vy : Fin 2 × Fin 1 := (1, 0)
/-- The argument of a unary relation formula. -/
abbrev v0 : Fin 1 × Fin 1 := (0, 0)

noncomputable def domF (t : Tg) : SL.Formula (Fin 1) :=
  match t with
  | .itm => itemF 0
  | .tgt => botF 0
  | .u => botF 0
  | .hi => posnF 0
  | _ => ⊤

noncomputable def leF (t t' : Tg) : SL.Formula (Fin 2 × Fin 1) :=
  if t.idx < t'.idx then ⊤ else if t = t' then (if t = .hi then bleF vx vy else oleF vx vy)
    else ⊥

noncomputable def num1F (t t' : Tg) : SL.Formula (Fin 2 × Fin 1) :=
  match t, t' with
  | .itm, .hi => bitF vx vy
  | .pad1, .u => ⊤
  | .pad2, .u => ⊤
  | .tgt, .u => ⊤
  | _, _ => ⊥

noncomputable def den1F (t t' : Tg) : SL.Formula (Fin 2 × Fin 1) :=
  match t, t' with
  | .itm, .u => ⊤
  | .pad1, .e2 => botF vy
  | .pad2, .e2 => botF vy
  | .tgt, .e3 => botF vy
  | _, _ => ⊥

noncomputable def num2F (t t' : Tg) : SL.Formula (Fin 2 × Fin 1) :=
  match t, t' with
  | .itm, .u => ⊤
  | .tgt, .hi => tgtF vy
  | _, _ => ⊥

noncomputable def den2F (t t' : Tg) : SL.Formula (Fin 2 × Fin 1) :=
  match t, t' with
  | .itm, .e4 => botF vy
  | .pad1, .u => ⊤
  | .pad2, .u => ⊤
  | .tgt, .u => ⊤
  | _, _ => ⊥

/-- **The interpretation.** -/
noncomputable def interp : RelFOInterpretation SL Spec.L Tg 1 where
  relFormula {n} R :=
    match n, R with
    | _, .col => fun t => if (t 0).IsCol then ⊤ else ⊥
    | _, .posn => fun t => if (t 0).IsCol then ⊥ else ⊤
    | _, .le => fun t => leF (t 0) (t 1)
    | _, .neg1 => fun t => if t 0 = .tgt then ⊤ else ⊥
    | _, .num1 => fun t => num1F (t 0) (t 1)
    | _, .den1 => fun t => den1F (t 0) (t 1)
    | _, .neg2 => fun t => if t 0 = .itm then ⊤ else ⊥
    | _, .num2 => fun t => num2F (t 0) (t 1)
    | _, .den2 => fun t => den2F (t 0) (t 1)
  domFormula := domF

section Realize

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] {α : Type} {v : α → A}

theorem realize_domF (t : Tg) (w : Fin 1 → A) : (domF t).Realize w ↔ DomP t (w 0) := by
  cases t <;> simp [domF, DomP]

theorem realize_leF (t t' : Tg) (w : Fin 2 × Fin 1 → A) :
    (leF t t').Realize w ↔ LeP t t' (w vx) (w vy) := by
  unfold leF LeP
  by_cases h1 : t.idx < t'.idx
  · simp [h1]
  · by_cases h2 : t = t'
    · subst h2; by_cases h3 : t = .hi <;> simp [h3]
    · simp [h1, h2]

theorem realize_num1F (t t' : Tg) (w : Fin 2 × Fin 1 → A) :
    (num1F t t').Realize w ↔ Num1P t t' (w vx) (w vy) := by
  cases t <;> cases t' <;> simp [num1F, Num1P]

theorem realize_den1F (t t' : Tg) (w : Fin 2 × Fin 1 → A) :
    (den1F t t').Realize w ↔ Den1P t t' (w vx) (w vy) := by
  cases t <;> cases t' <;> simp [den1F, Den1P]

theorem realize_num2F (t t' : Tg) (w : Fin 2 × Fin 1 → A) :
    (num2F t t').Realize w ↔ Num2P t t' (w vx) (w vy) := by
  cases t <;> cases t' <;> simp [num2F, Num2P]

theorem realize_den2F (t t' : Tg) (w : Fin 2 × Fin 1 → A) :
    (den2F t t').Realize w ↔ Den2P t t' (w vx) (w vy) := by
  cases t <;> cases t' <;> simp [den2F, Den2P]

end Realize

end ThmNine
