import Proof.Core
import DescriptiveComplexity.Problems.CliqueFamily
import DescriptiveComplexity.Relativized
import DescriptiveComplexity.OrderWalk

/-!
# The first-order interpretation of the reduction

Vertex Cover (on marked graphs, `DescriptiveComplexity.VertexCover`) is mapped to an instance
of k-Minimum Sufficient Reason by a relativized ordered two-dimensional interpretation.
The output universe has:

* one dimension `⟨dimV, (a, a)⟩` per vertex `a`, and two extra dimensions `dimX`, `dimY`
  (an extra edge `{X, Y}`, which keeps the bound `ℓ + 1` positive);
* for each level `h < H` and each edge `{a, b}` (with `a ≠ b`), a negative example
  `⟨neg h, (a, b)⟩` and a positive guard `⟨pos h, (a, b)⟩` (and the guard of the reversed
  pair `⟨pos h, (b, a)⟩`), plus the same for the extra edge (`negX h`, `posX h`, `posY h`);
* the input vector `⟨inp, (m, m)⟩` (the zero vector), `m` the minimum of the order;
* bit positions `⟨posn i, (m, m)⟩` for `i < B`.

The bound `ℓ` is marked on the dimensions of the marked vertices and on `dimX`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

/-- The source language: marked graphs with a linear order. -/
abbrev SrcL : Language := Language.markedGraph.sum Language.order

/-- The adjacency symbol over the ordered expansion. -/
abbrev adjSym : SrcL.Relations 2 := Sum.inl mgAdj

/-- The mark symbol over the ordered expansion. -/
abbrev markSym : SrcL.Relations 1 := Sum.inl mgMarked

/-- The tags of the interpretation. -/
inductive MTag (H B : ℕ) : Type
  | inp
  | dimV
  | dimX
  | dimY
  | neg (h : Fin H)
  | negX (h : Fin H)
  | pos (h : Fin H)
  | posX (h : Fin H)
  | posY (h : Fin H)
  | posn (i : Fin B)
  deriving DecidableEq, Fintype

namespace MTag

variable {H B : ℕ}

/-- Positive-example tags. -/
def isPos : MTag H B → Bool
  | pos _ | posX _ | posY _ => true
  | _ => false

/-- Negative-example tags. -/
def isNeg : MTag H B → Bool
  | neg _ | negX _ => true
  | _ => false

/-- The input-vector tag. -/
def isInp : MTag H B → Bool
  | inp => true
  | _ => false

/-- Dimension tags. -/
def isDim : MTag H B → Bool
  | dimV | dimX | dimY => true
  | _ => false

/-- Bit-position tags. -/
def isPosn : MTag H B → Bool
  | posn _ => true
  | _ => false

/-- Vector tags. -/
def isVec (t : MTag H B) : Bool := t.isPos || t.isNeg || t.isInp

/-- The level `h` of a vector tag (`0` for the others). -/
def lvl : MTag H B → ℕ
  | neg h | negX h | pos h | posX h | posY h => h
  | _ => 0

/-- Tags whose domain is the single tuple `(min, min)`. -/
def isSingle : MTag H B → Bool
  | inp | dimX | dimY | negX _ | posX _ | posY _ | posn _ => true
  | _ => false

end MTag

section Formulas

variable {α : Type}

/-- A formula that is `⊤` or `⊥` according to a Boolean. -/
noncomputable def tagF (b : Bool) : SrcL.Formula α := if b then ⊤ else ⊥

/-- Equality of two variables. -/
noncomputable def eqF (x y : α) : SrcL.Formula α := Term.equal (Term.var x) (Term.var y)

/-- Adjacency in either direction, and distinctness. -/
noncomputable def edgeF (x y : α) : SrcL.Formula α :=
  (Relations.formula₂ adjSym (Term.var x) (Term.var y) ⊔
    Relations.formula₂ adjSym (Term.var y) (Term.var x)) ⊓
    ∼(eqF x y)

/-- The mark. -/
noncomputable def markF (x : α) : SrcL.Formula α :=
  Relations.formula₁ markSym (Term.var x)

variable {H B : ℕ}

/-- The coordinate of the vector `(tv, (a, b))` in the dimension `(td, (c, _))` is `ε`. -/
noncomputable def smallF : MTag H B → MTag H B → α → α → α → SrcL.Formula α
  | .pos _, .dimV, a, _, c => eqF c a
  | .posX _, .dimX, _, _, _ => ⊤
  | .posY _, .dimY, _, _, _ => ⊤
  | _, _, _, _, _ => ⊥

/-- The coordinate of the vector `(tv, (a, b))` in the dimension `(td, (c, _))` is `1 + ε`
(unless it is `ε`). -/
noncomputable def bigF : MTag H B → MTag H B → α → α → α → SrcL.Formula α
  | .neg _, .dimV, a, b, c => eqF c a ⊔ eqF c b
  | .negX _, .dimX, _, _, _ => ⊤
  | .negX _, .dimY, _, _, _ => ⊤
  | .pos _, .dimV, _, b, c => eqF c b
  | .posX _, .dimY, _, _, _ => ⊤
  | .posY _, .dimX, _, _, _ => ⊤
  | _, _, _, _, _ => ⊥

/-- The semantic counterpart of `smallF`. -/
def SmallP {A : Type} : MTag H B → MTag H B → A → A → A → Prop
  | .pos _, .dimV, a, _, c => c = a
  | .posX _, .dimX, _, _, _ => True
  | .posY _, .dimY, _, _, _ => True
  | _, _, _, _, _ => False

/-- The semantic counterpart of `bigF`. -/
def BigP {A : Type} : MTag H B → MTag H B → A → A → A → Prop
  | .neg _, .dimV, a, b, c => c = a ∨ c = b
  | .negX _, .dimX, _, _, _ => True
  | .negX _, .dimY, _, _, _ => True
  | .pos _, .dimV, _, b, c => c = b
  | .posX _, .dimY, _, _, _ => True
  | .posY _, .dimX, _, _, _ => True
  | _, _, _, _, _ => False

/-- The bit `i` of the numerator of the coordinate. -/
noncomputable def numBitF (tv td : MTag H B) (i : ℕ) (a b c : α) : SrcL.Formula α :=
  (smallF tv td a b c ⊓ tagF (Nat.testBit 1 i)) ⊔
    (∼(smallF tv td a b c) ⊓ bigF tv td a b c ⊓ tagF (Nat.testBit (tv.lvl + 4) i))

end Formulas

/-- The interpretation. -/
noncomputable def interp (H B : ℕ) : RelFOInterpretation SrcL Spec.msr (MTag H B) 2 where
  toFOInterpretation :=
    { relFormula := fun {n} R =>
        match n, R with
        | _, .pos => fun t => tagF (t 0).isPos
        | _, .neg => fun t => tagF (t 0).isNeg
        | _, .inp => fun t => tagF (t 0).isInp
        | _, .dim => fun t => tagF (t 0).isDim
        | _, .posn => fun t => tagF (t 0).isPosn
        | _, .ell => fun t =>
            match t 0 with
            | .dimV => markF (0, 0)
            | .dimX => ⊤
            | _ => ⊥
        | _, .le => fun t =>
            match t 0, t 1 with
            | .posn i, .posn j => tagF (decide (i ≤ j))
            | _, _ => ⊥
        | _, .has => fun t => tagF ((t 0).isVec && (t 1).isDim)
        | _, .minus => fun _ => ⊥
        | _, .num => fun t =>
            match t 2 with
            | .posn i => numBitF (t 0) (t 1) i (0, 0) (0, 1) (1, 0)
            | _ => ⊥
        | _, .den => fun t =>
            match t 2 with
            | .posn i => tagF ((t 0).isVec && (t 1).isDim && Nat.testBit ((t 0).lvl + 3) i)
            | _ => ⊥ }
  domFormula := fun t =>
    match t with
    | .dimV => eqF 0 1
    | .neg _ => edgeF 0 1
    | .pos _ => edgeF 0 1
    | _ => eqF 0 1 ⊓ minF 0

/-! ### Realization of the formulas -/

section Realize

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

/-- The (symmetric, irreflexive) edge relation of the input graph. -/
def Edge (a b : A) : Prop := (MGAdj a b ∨ MGAdj b a) ∧ a ≠ b

omit [LinearOrder A] in
theorem Edge.symm {a b : A} (h : Edge a b) : Edge b a := ⟨h.1.symm, fun e => h.2 e.symm⟩

variable {α : Type} (v : α → A)

@[simp] theorem realize_tagF (b : Bool) : (tagF b : SrcL.Formula α).Realize v ↔ b = true := by
  cases b <;> simp [tagF]

@[simp] theorem realize_eqF (x y : α) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp] theorem realize_edgeF (x y : α) : (edgeF x y).Realize v ↔ Edge (v x) (v y) := by
  rw [edgeF, Formula.realize_inf, Formula.realize_sup, Formula.realize_rel₂,
    Formula.realize_rel₂, Formula.realize_not, realize_eqF]
  simp [Edge, MGAdj]

@[simp] theorem realize_markF (x : α) : (markF x).Realize v ↔ MGMarked (v x) := by
  rw [markF, Formula.realize_rel₁]
  simp [MGMarked]

variable {H B : ℕ}

@[simp] theorem realize_smallF (tv td : MTag H B) (a b c : α) :
    (smallF tv td a b c).Realize v ↔ SmallP tv td (v a) (v b) (v c) := by
  cases tv <;> cases td <;> simp [smallF, SmallP]

@[simp] theorem realize_bigF (tv td : MTag H B) (a b c : α) :
    (bigF tv td a b c).Realize v ↔ BigP tv td (v a) (v b) (v c) := by
  cases tv <;> cases td <;> simp [bigF, BigP]

theorem realize_numBitF (tv td : MTag H B) (i : ℕ) (a b c : α) :
    (numBitF tv td i a b c).Realize v ↔
      (SmallP tv td (v a) (v b) (v c) ∧ Nat.testBit 1 i = true) ∨
      (¬ SmallP tv td (v a) (v b) (v c) ∧ BigP tv td (v a) (v b) (v c) ∧
        Nat.testBit (tv.lvl + 4) i = true) := by
  simp [numBitF, and_assoc]

/-- The domains of the tags. -/
def Dom (t : MTag H B) (w : Fin 2 → A) : Prop :=
  match t with
  | .dimV => w 0 = w 1
  | .neg _ => Edge (w 0) (w 1)
  | .pos _ => Edge (w 0) (w 1)
  | _ => w 0 = w 1 ∧ ∀ a, w 0 ≤ a

theorem realize_dom (t : MTag H B) (w : Fin 2 → A) :
    ((interp H B).domFormula t).Realize w ↔ Dom t w := by
  cases t <;> simp [interp, Dom]

end Realize

/-! ### The relations of the interpreted structure -/

section Rel

variable {H B : ℕ} {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

/-- The interpreted structure. -/
abbrev M (H B : ℕ) (A : Type) [Language.markedGraph.Structure A] [LinearOrder A] : Type :=
  (interp H B).MapRel A

/-- The tag of an element. -/
abbrev tg (x : M H B A) : MTag H B := x.1.1

/-- The coordinates of an element. -/
abbrev co (x : M H B A) : Fin 2 → A := x.1.2

theorem pos_iff (x : M H B A) : Spec.MSPos x ↔ (tg x).isPos = true := realize_tagF _ _
theorem neg_iff (x : M H B A) : Spec.MSNeg x ↔ (tg x).isNeg = true := realize_tagF _ _
theorem inp_iff (x : M H B A) : Spec.MSInp x ↔ (tg x).isInp = true := realize_tagF _ _
theorem dim_iff (x : M H B A) : Spec.MSDim x ↔ (tg x).isDim = true := realize_tagF _ _
theorem posn_iff (x : M H B A) : Spec.MSPosn x ↔ (tg x).isPosn = true := realize_tagF _ _

theorem has_iff (x y : M H B A) :
    Spec.MSHas x y ↔ ((tg x).isVec && (tg y).isDim) = true := realize_tagF _ _

theorem not_minus (x y : M H B A) : ¬ Spec.MSMinus x y := by
  simp [Spec.MSMinus, RelFOInterpretation.relMap_mapRel, interp]

theorem ell_iff (x : M H B A) :
    Spec.MSEll x ↔ (tg x = .dimV ∧ MGMarked (co x 0)) ∨ tg x = .dimX := by
  obtain ⟨⟨t, w⟩, hw⟩ := x
  cases t <;> simp [Spec.MSEll, RelFOInterpretation.relMap_mapRel, interp]

theorem le_iff (x y : M H B A) :
    Spec.MSLe x y ↔ ∃ i j, tg x = .posn i ∧ tg y = .posn j ∧ i ≤ j := by
  obtain ⟨⟨t, w⟩, hw⟩ := x
  obtain ⟨⟨t', w'⟩, hw'⟩ := y
  cases t <;> cases t' <;> simp [Spec.MSLe, RelFOInterpretation.relMap_mapRel, interp, tg]

theorem num_iff (v d x : M H B A) :
    Spec.MSNum v d x ↔ ∃ i, tg x = .posn i ∧
      ((SmallP (tg v) (tg d) (co v 0) (co v 1) (co d 0) ∧ Nat.testBit 1 i = true) ∨
      (¬ SmallP (tg v) (tg d) (co v 0) (co v 1) (co d 0) ∧ BigP (tg v) (tg d) (co v 0) (co v 1) (co d 0) ∧
        Nat.testBit ((tg v).lvl + 4) i = true)) := by
  obtain ⟨⟨t, w⟩, hw⟩ := x
  cases t <;> simp [Spec.MSNum, RelFOInterpretation.relMap_mapRel, interp, realize_numBitF, tg, co]

theorem den_iff (v d x : M H B A) :
    Spec.MSDen v d x ↔ ∃ i, tg x = .posn i ∧ (tg v).isVec = true ∧ (tg d).isDim = true ∧
      Nat.testBit ((tg v).lvl + 3) i = true := by
  obtain ⟨⟨t, w⟩, hw⟩ := x
  cases t <;> simp [Spec.MSDen, RelFOInterpretation.relMap_mapRel, interp, and_assoc, tg]

end Rel

end Proof
