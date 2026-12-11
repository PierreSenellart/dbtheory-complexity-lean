import Spec
import DescriptiveComplexity.Problems.ExactCover
import DescriptiveComplexity.OrderWalk

/-!
# The first-order interpretation of the reduction from Exact Cover
-/

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity

/-- Kinds of items. -/
inductive IK | mk0 | mk1 | dm | pd0 | pd1 | r0 | rs | z1 | z2
deriving DecidableEq

instance : Fintype IK where
  elems := {IK.mk0, IK.mk1, IK.dm, IK.pd0, IK.pd1, IK.r0, IK.rs, IK.z1, IK.z2}
  complete := by intro x; cases x <;> simp

/-- Tags: items, and positions `(g, r)`. -/
inductive Tg | it (k : IK) | ps (g : Fin 8) (r : Fin 4)
deriving DecidableEq

/-- An enumeration of the tags. -/
def Tg.toSum : Tg → IK ⊕ (Fin 8 × Fin 4)
  | .it k => Sum.inl k
  | .ps g r => Sum.inr (g, r)

noncomputable instance : Fintype Tg :=
  Fintype.ofInjective Tg.toSum (by
    intro a b h; cases a <;> cases b <;> simp_all [Tg.toSum])

instance : Finite Tg := inferInstance

/-- The ordered source vocabulary. -/
abbrev LS : Language := Language.setSystem.sum Language.order

/-- The symbols of the source, in the ordered language. -/
def elSym : LS.Relations 1 := Sum.inl ssElem
/-- The symbols of the source, in the ordered language. -/
def faSym : LS.Relations 1 := Sum.inl ssFam
/-- The symbols of the source, in the ordered language. -/
def meSym : LS.Relations 2 := Sum.inl ssMem

section Builders

variable {α : Type}

/-- `elem(x)`. -/
noncomputable def elF (x : α) : LS.Formula α := Relations.formula₁ elSym (Term.var x)
/-- `fam(x)`. -/
noncomputable def faF (x : α) : LS.Formula α := Relations.formula₁ faSym (Term.var x)
/-- `mem(x, y)`. -/
noncomputable def meF (x y : α) : LS.Formula α :=
  Relations.formula₂ meSym (Term.var x) (Term.var y)
/-- `x = y`. -/
noncomputable def eqF (x y : α) : LS.Formula α := Term.equal (Term.var x) (Term.var y)
/-- `x` is the minimum. -/
noncomputable def mnF (x : α) : LS.Formula α := minF (L := Language.setSystem) x
/-- `x < y`. -/
noncomputable def ltF' (x y : α) : LS.Formula α := ltF (L := Language.setSystem) x y

variable {A : Type} [Language.setSystem.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_elF (x : α) : (elF x).Realize v ↔ SSElem (v x) := by
  rw [elF, Formula.realize_rel₁, elSym, DescriptiveComplexity.relMap_sumInl]; simp only [Term.realize_var]; rfl
@[simp] theorem realize_faF (x : α) : (faF x).Realize v ↔ SSFam (v x) := by
  rw [faF, Formula.realize_rel₁, faSym, DescriptiveComplexity.relMap_sumInl]; simp only [Term.realize_var]; rfl
@[simp] theorem realize_meF (x y : α) : (meF x y).Realize v ↔ SSMem (v x) (v y) := by
  rw [meF, Formula.realize_rel₂, meSym, DescriptiveComplexity.relMap_sumInl]; simp only [Term.realize_var]; rfl
@[simp] theorem realize_eqF (x y : α) : (eqF x y).Realize v ↔ v x = v y := by
  rw [eqF, Formula.realize_equal]; rfl
@[simp] theorem realize_mnF (x : α) : (mnF x).Realize v ↔ ∀ a : A, v x ≤ a := by
  rw [mnF, realize_minF]
@[simp] theorem realize_ltF' (x y : α) : (ltF' x y).Realize v ↔ v x < v y := by
  rw [ltF', realize_ltF]

end Builders

/-! ### Defining formulas -/

/-- Domain formulas. -/
noncomputable def domF : Tg → LS.Formula (Fin 2)
  | .it .mk0 => faF 0 ⊓ eqF 1 0
  | .it .mk1 => faF 0 ⊓ eqF 1 0
  | .it .pd0 => faF 0 ⊓ eqF 1 0
  | .it .pd1 => faF 0 ⊓ eqF 1 0
  | .it .dm => elF 0 ⊓ faF 1 ⊓ meF 0 1
  | .it .r0 => mnF 0 ⊓ mnF 1
  | .it .z1 => mnF 0 ⊓ mnF 1
  | .it .z2 => mnF 0 ⊓ mnF 1
  | .it .rs => elF 0 ⊓ eqF 1 0
  | .ps _ _ => ⊤

/-- The order of the positions: lexicographic on `(g, a, b, r)`. -/
noncomputable def leF2 (g : Fin 8) (r : Fin 4) (g' : Fin 8) (r' : Fin 4) : LS.Formula (Fin 2 × Fin 2) :=
  if g < g' then ⊤ else if g' < g then ⊥ else
    ltF' (0, 0) (1, 0) ⊔ (eqF (0, 0) (1, 0) ⊓
      (ltF' (0, 1) (1, 1) ⊔ (eqF (0, 1) (1, 1) ⊓ (if r ≤ r' then ⊤ else ⊥))))

/-- The bits of the items. -/
noncomputable def bitF2 (k : IK) (g : Fin 8) (r : Fin 4) : LS.Formula (Fin 2 × Fin 2) :=
  match k with
  | .mk0 => if g = 2 ∧ r = 3 then eqF (1, 0) (0, 0) ⊓ mnF (1, 1) else ⊥
  | .mk1 => if g = 2 ∧ r = 3 then eqF (1, 0) (0, 0) ⊓ mnF (1, 1)
      else if g = 0 ∧ r = 0 then mnF (1, 0) ⊓ mnF (1, 1) else ⊥
  | .dm => if g = 2 ∧ r = 3 then eqF (1, 0) (0, 1) ⊓ mnF (1, 1)
      else if g = 1 ∧ r = 2 then eqF (1, 0) (0, 0) ⊓ eqF (1, 1) (0, 1) else ⊥
  | .pd0 => if g = 3 ∧ r = 3 then eqF (1, 0) (0, 0) ⊓ mnF (1, 1) else ⊥
  | .pd1 => if g = 3 ∧ r = 3 then eqF (1, 0) (0, 0) ⊓ mnF (1, 1)
      else if g = 0 ∧ r = 0 then mnF (1, 0) ⊓ mnF (1, 1) else ⊥
  | .r0 => ⊥
  | .rs => if g = 1 ∧ r = 1 then eqF (1, 0) (0, 0) ⊓ mnF (1, 1) else ⊥
  | .z1 => if g = 4 ∧ r = 3 then mnF (1, 0) ⊓ mnF (1, 1) else ⊥
  | .z2 => if g = 5 ∧ r = 3 then mnF (1, 0) ⊓ mnF (1, 1) else ⊥

/-- The bits of the numerator of the threshold. -/
noncomputable def numF (g : Fin 8) (r : Fin 4) : LS.Formula (Fin 1 × Fin 2) :=
  if g = 0 ∧ r = 0 then mnF (0, 0) ⊓ mnF (0, 1)
  else if g = 1 ∧ r = 1 then elF (0, 0) ⊓ mnF (0, 1)
  else if g = 1 ∧ r = 2 then elF (0, 0) ⊓ faF (0, 1) ⊓ meF (0, 0) (0, 1)
  else if (g = 2 ∨ g = 3) ∧ r = 3 then faF (0, 0) ⊓ mnF (0, 1)
  else if (g = 4 ∨ g = 5) ∧ r = 3 then mnF (0, 0) ⊓ mnF (0, 1)
  else ⊥

/-- The bits of the denominator of the threshold. -/
noncomputable def denF (g : Fin 8) (r : Fin 4) : LS.Formula (Fin 1 × Fin 2) :=
  if g = 0 ∧ r = 0 then mnF (0, 0) ⊓ mnF (0, 1) else ⊥

/-- The marked positions. -/
noncomputable def markF (g : Fin 8) (r : Fin 4) : LS.Formula (Fin 1 × Fin 2) :=
  if g = 6 ∧ r ≠ 3 then faF (0, 0) ⊓ eqF (0, 1) (0, 0)
  else if g = 6 ∧ r = 3 then elF (0, 0) ⊓ eqF (0, 1) (0, 0)
  else if g = 7 ∧ r = 0 then elF (0, 0) ⊓ faF (0, 1) ⊓ meF (0, 0) (0, 1)
  else if g = 7 ∧ r ≠ 0 then mnF (0, 0) ⊓ mnF (0, 1)
  else ⊥

/-- The relativized interpretation. -/
noncomputable def interp : RelFOInterpretation LS Spec.diversityInst Tg 2 where
  relFormula {n} R :=
    match n, R with
    | _, .item => fun t => match t 0 with | .it _ => ⊤ | .ps _ _ => ⊥
    | _, .posn => fun t => match t 0 with | .it _ => ⊥ | .ps _ _ => ⊤
    | _, .le => fun t => match t 0, t 1 with | .ps g r, .ps g' r' => leF2 g r g' r' | _, _ => ⊥
    | _, .bit => fun t => match t 0, t 1 with | .it k, .ps g r => bitF2 k g r | _, _ => ⊥
    | _, .num => fun t => match t 0 with | .ps g r => numF g r | .it _ => ⊥
    | _, .den => fun t => match t 0 with | .ps g r => denF g r | .it _ => ⊥
    | _, .mark => fun t => match t 0 with | .ps g r => markF g r | .it _ => ⊥
  domFormula := domF

end Proof.Red
