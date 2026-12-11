import Proof.Core
import DescriptiveComplexity.Relativized
import DescriptiveComplexity.OrderWalk

/-!
# The first-order interpretation of NAE-SAT into the normal-bound problem

Tags (dimension 1, over the ordered expansion of `Language.sat`):

* `lit b` on `x`: the literal `(x, b)`, a variable of the output;
* `rowLit b` on `x`: the constraint `(∅, {(x, b)}, 1)`;
* `rowPair` on `x`: the constraint `({(x, true), (x, false)}, [n], 0)`;
* `rowCl s` on a clause `c`: the constraint `(litsOf c s, [n], 0)`;
* `pos0`, `pos1` on the minimum: the two bit positions.

The numbers are `1/1` (literal rows), `0/1` (other rows) and the threshold `2/1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

open FirstOrder Language Structure DescriptiveComplexity Spec

namespace NDProof

/-- The tags of the interpretation. -/
inductive Tg
  | lit (b : Bool)
  | rowLit (b : Bool)
  | rowPair
  | rowCl (s : Bool)
  | pos0
  | pos1
  deriving DecidableEq, Fintype

/-- The source vocabulary: CNF formulas with a linear order. -/
abbrev Ls : Language := Language.sat.sum Language.order

/-- `isClause` in the ordered expansion. -/
abbrev sIsCl : Ls.Relations 1 := Sum.inl satIsClause
/-- `posIn` in the ordered expansion. -/
abbrev sPos : Ls.Relations 2 := Sum.inl satPosIn
/-- `negIn` in the ordered expansion. -/
abbrev sNeg : Ls.Relations 2 := Sum.inl satNegIn

section Formulas

variable {α : Type}

/-- `isClause v`. -/
noncomputable def isClF (v : α) : Ls.Formula α :=
  Relations.formula₁ sIsCl (Term.var v)

/-- `posIn c x`. -/
noncomputable def posF (c x : α) : Ls.Formula α :=
  Relations.formula₂ sPos (Term.var c) (Term.var x)

/-- `negIn c x`. -/
noncomputable def negF (c x : α) : Ls.Formula α :=
  Relations.formula₂ sNeg (Term.var c) (Term.var x)

/-- `x = y`. -/
noncomputable def eqF (x y : α) : Ls.Formula α :=
  Term.equal (Term.var x) (Term.var y)

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_isClF (x : α) : (isClF x).Realize v ↔ RelMap satIsClause ![v x] := by
  rw [isClF, Formula.realize_rel₁]
  simp

@[simp] theorem realize_posF (c x : α) :
    (posF c x).Realize v ↔ RelMap satPosIn ![v c, v x] := by
  rw [posF, Formula.realize_rel₂]
  simp

@[simp] theorem realize_negF (c x : α) :
    (negF c x).Realize v ↔ RelMap satNegIn ![v c, v x] := by
  rw [negF, Formula.realize_rel₂]
  simp

@[simp] theorem realize_eqF (x y : α) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

end Formulas

/-- The interpretation. -/
noncomputable def interp : RelFOInterpretation Ls Language.normalDC Tg 1 where
  relFormula {n} R :=
    match n, R with
    | _, .var => fun t =>
      match t 0 with
      | .lit _ => ⊤
      | _ => ⊥
    | _, .con => fun t =>
      match t 0 with
      | .rowLit _ => ⊤
      | .rowPair => ⊤
      | .rowCl _ => ⊤
      | _ => ⊥
    | _, .pos => fun t =>
      match t 0 with
      | .pos0 => ⊤
      | .pos1 => ⊤
      | _ => ⊥
    | _, .inX => fun t =>
      match t 0, t 1 with
      | .rowPair, .lit _ => eqF (0, 0) (1, 0)
      | .rowCl s, .lit b => if b = s then posF (0, 0) (1, 0) else negF (0, 0) (1, 0)
      | _, _ => ⊥
    | _, .inY => fun t =>
      match t 0, t 1 with
      | .rowLit b', .lit b => if b = b' then eqF (0, 0) (1, 0) else ⊥
      | .rowPair, .lit _ => ⊤
      | .rowCl _, .lit _ => ⊤
      | _, _ => ⊥
    | _, .cNum => fun t =>
      match t 0, t 1 with
      | .rowLit _, .pos0 => ⊤
      | _, _ => ⊥
    | _, .cDen => fun t =>
      match t 0, t 1 with
      | .rowLit _, .pos0 => ⊤
      | .rowPair, .pos0 => ⊤
      | .rowCl _, .pos0 => ⊤
      | _, _ => ⊥
    | _, .bNum => fun t =>
      match t 0 with
      | .pos1 => ⊤
      | _ => ⊥
    | _, .bDen => fun t =>
      match t 0 with
      | .pos0 => ⊤
      | _ => ⊥
    | _, .le => fun t =>
      match t 0, t 1 with
      | .pos0, .pos0 => ⊤
      | .pos0, .pos1 => ⊤
      | .pos1, .pos1 => ⊤
      | _, _ => ⊥
  domFormula t :=
    match t with
    | .rowCl _ => isClF 0
    | .pos0 => minF (L := Language.sat) 0
    | .pos1 => minF (L := Language.sat) 0
    | _ => ⊤

/-! ### Semantics of the interpreted relations -/

/-- Variable tags. -/
def isVarT : Tg → Prop
  | .lit _ => True
  | _ => False

/-- Constraint tags. -/
def isConT : Tg → Prop
  | .rowLit _ => True
  | .rowPair => True
  | .rowCl _ => True
  | _ => False

/-- Position tags. -/
def isPosT : Tg → Prop
  | .pos0 => True
  | .pos1 => True
  | _ => False

section Sem

variable {A : Type} [Language.sat.Structure A]

/-- Semantics of `inX`. -/
def inXS : Tg → Tg → A → A → Prop
  | .rowPair, .lit _, x, y => x = y
  | .rowCl s, .lit b, c, x => if b = s then RelMap satPosIn ![c, x] else RelMap satNegIn ![c, x]
  | _, _, _, _ => False

/-- Semantics of `inY`. -/
def inYS : Tg → Tg → A → A → Prop
  | .rowLit b', .lit b, x, y => b = b' ∧ x = y
  | .rowPair, .lit _, _, _ => True
  | .rowCl _, .lit _, _, _ => True
  | _, _, _, _ => False

end Sem

/-- Semantics of `cNum`. -/
def cNumS : Tg → Tg → Prop
  | .rowLit _, .pos0 => True
  | _, _ => False

/-- Semantics of `cDen`. -/
def cDenS : Tg → Tg → Prop
  | .rowLit _, .pos0 => True
  | .rowPair, .pos0 => True
  | .rowCl _, .pos0 => True
  | _, _ => False

/-- Semantics of `le`. -/
def leS : Tg → Tg → Prop
  | .pos0, .pos0 => True
  | .pos0, .pos1 => True
  | .pos1, .pos1 => True
  | _, _ => False

/-- Semantics of `bNum`. -/
def bNumS : Tg → Prop
  | .pos1 => True
  | _ => False

/-- Semantics of `bDen`. -/
def bDenS : Tg → Prop
  | .pos0 => True
  | _ => False

section Map

variable (A : Type) [Language.sat.Structure A] [LinearOrder A]

/-- The output structure. -/
abbrev M : Type := interp.MapRel A

variable {A}

theorem ndVar_iff (p : M A) : NDVar p ↔ isVarT p.1.1 := by
  obtain ⟨⟨t, w⟩, hd⟩ := p
  unfold NDVar
  rw [RelFOInterpretation.relMap_mapRel]
  cases t <;> simp [interp, isVarT]

theorem ndCon_iff (p : M A) : NDCon p ↔ isConT p.1.1 := by
  obtain ⟨⟨t, w⟩, hd⟩ := p
  unfold NDCon
  rw [RelFOInterpretation.relMap_mapRel]
  cases t <;> simp [interp, isConT]

theorem ndPos_iff (p : M A) : NDPos p ↔ isPosT p.1.1 := by
  obtain ⟨⟨t, w⟩, hd⟩ := p
  unfold NDPos
  rw [RelFOInterpretation.relMap_mapRel]
  cases t <;> simp [interp, isPosT]

theorem ndBNum_iff (p : M A) : NDBNum p ↔ bNumS p.1.1 := by
  obtain ⟨⟨t, w⟩, hd⟩ := p
  unfold NDBNum
  rw [RelFOInterpretation.relMap_mapRel]
  cases t <;> simp [interp, bNumS]

theorem ndBDen_iff (p : M A) : NDBDen p ↔ bDenS p.1.1 := by
  obtain ⟨⟨t, w⟩, hd⟩ := p
  unfold NDBDen
  rw [RelFOInterpretation.relMap_mapRel]
  cases t <;> simp [interp, bDenS]

theorem ndInX_iff (p q : M A) : NDInX p q ↔ inXS p.1.1 q.1.1 (p.1.2 0) (q.1.2 0) := by
  obtain ⟨⟨t, w⟩, hd⟩ := p
  obtain ⟨⟨t', w'⟩, hd'⟩ := q
  unfold NDInX
  rw [RelFOInterpretation.relMap_mapRel]
  cases t <;> cases t' <;> simp [interp, inXS] <;> split_ifs <;> simp

theorem ndInY_iff (p q : M A) : NDInY p q ↔ inYS p.1.1 q.1.1 (p.1.2 0) (q.1.2 0) := by
  obtain ⟨⟨t, w⟩, hd⟩ := p
  obtain ⟨⟨t', w'⟩, hd'⟩ := q
  unfold NDInY
  rw [RelFOInterpretation.relMap_mapRel]
  cases t <;> cases t' <;> simp [interp, inYS] <;> split_ifs <;> simp_all

theorem ndCNum_iff (p q : M A) : NDCNum p q ↔ cNumS p.1.1 q.1.1 := by
  obtain ⟨⟨t, w⟩, hd⟩ := p
  obtain ⟨⟨t', w'⟩, hd'⟩ := q
  unfold NDCNum
  rw [RelFOInterpretation.relMap_mapRel]
  cases t <;> cases t' <;> simp [interp, cNumS]

theorem ndCDen_iff (p q : M A) : NDCDen p q ↔ cDenS p.1.1 q.1.1 := by
  obtain ⟨⟨t, w⟩, hd⟩ := p
  obtain ⟨⟨t', w'⟩, hd'⟩ := q
  unfold NDCDen
  rw [RelFOInterpretation.relMap_mapRel]
  cases t <;> cases t' <;> simp [interp, cDenS]

theorem ndLe_iff (p q : M A) : NDLe p q ↔ leS p.1.1 q.1.1 := by
  obtain ⟨⟨t, w⟩, hd⟩ := p
  obtain ⟨⟨t', w'⟩, hd'⟩ := q
  unfold NDLe
  rw [RelFOInterpretation.relMap_mapRel]
  cases t <;> cases t' <;> simp [interp, leS]

end Map

end NDProof
