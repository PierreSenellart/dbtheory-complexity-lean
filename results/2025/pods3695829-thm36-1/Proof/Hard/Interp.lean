import Proof.Hard.Cover
import Proof.Red.Main
import DescriptiveComplexity.Problems.ExactCover
import DescriptiveComplexity.Ordered

/-!
# The reduction from Exact Cover: the interpretation

An ordered set system `A` is mapped to the instance, in dimension `2`, whose constants are the
points `(cst, a, ⊥)`, whose bag entries are one point per fact of the database (each of
multiplicity `1`), and which has a single bit position `(pos, ⊥, ⊥)`.
-/

set_option linter.unusedSectionVars false

namespace Proof.Hard

open FirstOrder Language Structure DescriptiveComplexity Problem

/-- The fixed part: the class `c` and the linear query of the lower bound. -/
def param0 (c : Case) : Param where
  case := c
  query := query0
  wf := query0_wf
  mem := by cases c; exacts [trivial, query0_linear]

/-- The ordered expansion of the vocabulary of set systems. -/
abbrev SSO : Language := Language.setSystem.sum Language.order

/-- The tags. -/
inductive HT
  | cst
  | inE
  | outE
  | memE
  | elemE
  | endE
  | pos
  deriving DecidableEq

instance : Fintype HT where
  elems := {.cst, .inE, .outE, .memE, .elemE, .endE, .pos}
  complete := by intro x; cases x <;> simp

instance : Nonempty HT := ⟨.cst⟩

/-- The tags of bag entries. -/
def HT.isEntry : HT → Bool
  | .inE | .outE | .memE | .elemE | .endE => true
  | _ => false

/-- The ground-element symbol. -/
abbrev elemSym : SSO.Relations 1 := Sum.inl ssElem
/-- The family symbol. -/
abbrev famSym : SSO.Relations 1 := Sum.inl ssFam
/-- The incidence symbol. -/
abbrev memSym : SSO.Relations 2 := Sum.inl ssMem

section Builders

variable {α : Type}

/-- `x` is a ground element. -/
def elemF (x : α) : SSO.Formula α := Relations.formula₁ elemSym (Term.var x)
/-- `x` is a set of the family. -/
def famF (x : α) : SSO.Formula α := Relations.formula₁ famSym (Term.var x)
/-- The element `x` belongs to the set `s`. -/
def memF (x s : α) : SSO.Formula α := Relations.formula₂ memSym (Term.var x) (Term.var s)
/-- `x = y`. -/
def eqF (x y : α) : SSO.Formula α := Term.equal (Term.var x) (Term.var y)
/-- `z` is the least element. -/
noncomputable def botF (z : α) : SSO.Formula α :=
  Formula.iAlls Unit (Relations.formula₂ leSymb (Term.var (Sum.inl z)) (Term.var (Sum.inr ())))

end Builders

variable (c : Case)

/-- The formulas of the `db` relations. -/
noncomputable def dbIn (t : Fin 1 → HT) : SSO.Formula (Fin 1 × Fin 2) :=
  if t 0 = .cst then famF (0, 0) ⊓ botF (0, 1) else ⊥
noncomputable def dbMem (t : Fin 2 → HT) : SSO.Formula (Fin 2 × Fin 2) :=
  if t 0 = .cst ∧ t 1 = .cst then
    famF (0, 0) ⊓ (botF (0, 1) ⊓ (elemF (1, 0) ⊓ (botF (1, 1) ⊓ memF (1, 0) (0, 0))))
  else ⊥
noncomputable def dbElem (t : Fin 1 → HT) : SSO.Formula (Fin 1 × Fin 2) :=
  if t 0 = .cst then elemF (0, 0) ⊓ botF (0, 1) else ⊥

/-- The formulas of the `bag` relations. -/
noncomputable def bagIn (tag : HT) (t : Fin 2 → HT) : SSO.Formula (Fin 2 × Fin 2) :=
  if t 0 = tag ∧ t 1 = .cst then
    eqF (0, 0) (1, 0) ⊓ (botF (0, 1) ⊓ (botF (1, 1) ⊓ famF (0, 0)))
  else ⊥
noncomputable def bagMem (t : Fin 3 → HT) : SSO.Formula (Fin 3 × Fin 2) :=
  if t 0 = .memE ∧ t 1 = .cst ∧ t 2 = .cst then
    eqF (0, 0) (1, 0) ⊓ (eqF (0, 1) (2, 0) ⊓ (botF (1, 1) ⊓ (botF (2, 1) ⊓
      (famF (0, 0) ⊓ (elemF (0, 1) ⊓ memF (0, 1) (0, 0))))))
  else ⊥
noncomputable def bagElem (t : Fin 2 → HT) : SSO.Formula (Fin 2 × Fin 2) :=
  if t 0 = .elemE ∧ t 1 = .cst then
    eqF (0, 0) (1, 0) ⊓ (botF (0, 1) ⊓ (botF (1, 1) ⊓ elemF (0, 0)))
  else ⊥
noncomputable def bagEnd (t : Fin 1 → HT) : SSO.Formula (Fin 1 × Fin 2) :=
  if t 0 = .endE then botF (0, 0) ⊓ botF (0, 1) else ⊥

/-- The defining formula of `db P`. -/
noncomputable def dbForm (P : Pred) : (Fin P.arity → HT) → SSO.Formula (Fin P.arity × Fin 2) :=
  if h1 : P = pIn then h1 ▸ dbIn
  else if h2 : P = pOut then h2 ▸ dbIn
  else if h3 : P = pMem then h3 ▸ dbMem
  else if h4 : P = pElem then h4 ▸ dbElem
  else if h5 : P = pEnd then h5 ▸ (fun _ => ⊤)
  else fun _ => ⊥

/-- The defining formula of `bag P`. -/
noncomputable def bagForm (P : Pred) :
    (Fin (P.arity + 1) → HT) → SSO.Formula (Fin (P.arity + 1) × Fin 2) :=
  if h1 : P = pIn then h1 ▸ bagIn .inE
  else if h2 : P = pOut then h2 ▸ bagIn .outE
  else if h3 : P = pMem then h3 ▸ bagMem
  else if h4 : P = pElem then h4 ▸ bagElem
  else if h5 : P = pEnd then h5 ▸ bagEnd
  else fun _ => ⊥

/-- **The interpretation.** -/
noncomputable def ecInterp : FOInterpretation SSO (Spec.L (param0 c)) HT 2 where
  relFormula {n} R :=
    match n, R with
    | _, .cst => fun t => if t 0 = .cst then ⊤ else if t 0 = .pos then
        ∼(botF (0, 0) ⊓ botF (0, 1)) else ⊥
    | _, .entry => fun t => if (t 0).isEntry then ⊤ else ⊥
    | _, .posn => fun t => if t 0 = .pos then botF (0, 0) ⊓ botF (0, 1) else ⊥
    | _, .foreign => fun _ => ⊥
    | _, .le => fun t => if t 0 = .pos ∧ t 1 = .pos then
        botF (0, 0) ⊓ (botF (0, 1) ⊓ (botF (1, 0) ⊓ botF (1, 1))) else ⊥
    | _, .bit => fun t => if (t 0).isEntry ∧ t 1 = .pos then botF (1, 0) ⊓ botF (1, 1) else ⊥
    | _, .ans => fun _ => ⊤
    | _, .db P _ => dbForm P
    | _, .bag P _ => bagForm P

end Proof.Hard
