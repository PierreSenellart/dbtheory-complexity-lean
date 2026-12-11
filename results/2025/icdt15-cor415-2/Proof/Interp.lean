import Proof.Sem
import Proof.Tree

/-!
# The interpretation

A relativized ordered first-order interpretation of `Spec.Lang` in `Language.satPair`, of
dimension `5`, whose output on `A` is the tree of `Red.inst A`.
-/

set_option linter.unusedSectionVars false

namespace Red

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The ordered vocabulary of SAT-UNSAT instances. -/
abbrev LS : Language := Language.satPair.sum Language.order

/-- The tags of the interpretation. -/
inductive Tg
  /-- The root. -/
  | root
  /-- The query (`false`) or the candidate (`true`). -/
  | cq (k : Bool)
  /-- A node of the constant part `CT` (the examples). -/
  | cst (u : U CT)
  /-- An atom of group `g`, in copy `k`. -/
  | atom (k : Bool) (g : Fin 6)
  /-- The relation name of an atom. -/
  | name (k : Bool) (g : Fin 6)
  /-- A digit of a relation name. -/
  | nbit (k : Bool) (g : Fin 6) (i : Fin 5)
  /-- An argument of an atom. -/
  | arg (k : Bool) (g : Fin 6) (j : Fin 3)
  /-- A digit of an argument, at the position of the variable index `(σ, w 3, w 4)`. -/
  | abit (k : Bool) (g : Fin 6) (j : Fin 3) (σ : Fin 6)
  deriving DecidableEq, Fintype

/-! ## Formula builders -/

section Builders

variable {α : Type}

/-- `x ≤ y`. -/
def fle (i j : α) : LS.Formula α := Term.le (Term.var (Sum.inl i)) (Term.var (Sum.inl j))
/-- `x < y`. -/
def flt (i j : α) : LS.Formula α := Term.lt (Term.var (Sum.inl i)) (Term.var (Sum.inl j))
/-- `x = y`. -/
def feq (i j : α) : LS.Formula α := Term.equal (Term.var i) (Term.var j)
/-- `x` is the minimum. -/
def fmin (i : α) : LS.Formula α := ∀' Term.le (Term.var (Sum.inl i)) (Term.var (Sum.inr 0))
/-- `x` is the maximum. -/
def fmax (i : α) : LS.Formula α := ∀' Term.le (Term.var (Sum.inr 0)) (Term.var (Sum.inl i))
/-- `y` is the successor of `x`. -/
def fsucc (i j : α) : LS.Formula α :=
  flt i j ⊓ ∀' ∼(Term.lt (Term.var (Sum.inl i)) (Term.var (Sum.inr 0)) ⊓
    Term.lt (Term.var (Sum.inr 0)) (Term.var (Sum.inl j)))
/-- `c` is a clause of side `s`. -/
def fcl (s : Bool) (i : α) : LS.Formula α :=
  Relations.formula₁ (Sum.inl (clSym s) : LS.Relations 1) (Term.var i)
/-- Positive occurrence. -/
def fpos (s : Bool) (i j : α) : LS.Formula α :=
  Relations.formula₂ (Sum.inl (posSym s) : LS.Relations 2) (Term.var i) (Term.var j)
/-- Negative occurrence. -/
def fneg (s : Bool) (i j : α) : LS.Formula α :=
  Relations.formula₂ (Sum.inl (negSym s) : LS.Relations 2) (Term.var i) (Term.var j)
/-- A formula or its negation. -/
def fsgn (b : Bool) (φ : LS.Formula α) : LS.Formula α := if b then φ else ∼φ

variable {A : Type} [Language.satPair.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_fle (i j : α) : (fle i j).Realize v ↔ v i ≤ v j := by
  simp [fle, Formula.Realize]
@[simp] theorem realize_flt (i j : α) : (flt i j).Realize v ↔ v i < v j := by
  simp [flt, Formula.Realize]
@[simp] theorem realize_feq (i j : α) : (feq i j).Realize v ↔ v i = v j := by
  simp [feq]
@[simp] theorem realize_fmin (i : α) : (fmin i).Realize v ↔ IsMinP (v i) := by
  simp [fmin, Formula.Realize, IsMinP, Fin.snoc]
@[simp] theorem realize_fmax (i : α) : (fmax i).Realize v ↔ IsMaxP (v i) := by
  simp [fmax, Formula.Realize, IsMaxP, Fin.snoc]
@[simp] theorem realize_fsucc (i j : α) : (fsucc i j).Realize v ↔ SuccP (v i) (v j) := by
  rw [fsucc, Formula.realize_inf, realize_flt]
  simp [Formula.Realize, SuccP, Fin.snoc]
@[simp] theorem realize_fcl (s : Bool) (i : α) : (fcl s i).Realize v ↔ IsCl s (v i) := by
  unfold fcl IsCl
  change RelMap (L := LS) (Sum.inl (clSym s)) _ ↔ _
  exact Iff.of_eq (congrArg _ (by funext j; fin_cases j; rfl))
@[simp] theorem realize_fpos (s : Bool) (i j : α) : (fpos s i j).Realize v ↔ PosR s (v i) (v j) := by
  unfold fpos PosR
  change RelMap (L := LS) (Sum.inl (posSym s)) _ ↔ _
  exact Iff.of_eq (congrArg _ (by funext j; fin_cases j <;> rfl))
@[simp] theorem realize_fneg (s : Bool) (i j : α) : (fneg s i j).Realize v ↔ NegR s (v i) (v j) := by
  unfold fneg NegR
  change RelMap (L := LS) (Sum.inl (negSym s)) _ ↔ _
  exact Iff.of_eq (congrArg _ (by funext j; fin_cases j <;> rfl))
@[simp] theorem realize_fsgn (b : Bool) (φ : LS.Formula α) :
    (fsgn b φ).Realize v ↔ (φ.Realize v ↔ b = true) := by
  cases b <;> simp [fsgn]

end Builders

/-! ## The defining formulas -/

section Defs

variable {α : Type}

/-- The first three coordinates. -/
def c3 (i : Fin 3) : Fin 5 := Fin.castLE (by norm_num) i

@[simp] theorem c3_0 : c3 0 = 0 := rfl
@[simp] theorem c3_1 : c3 1 = 1 := rfl
@[simp] theorem c3_2 : c3 2 = 2 := rfl

/-- All coordinates are the minimum. -/
def allMinF (v : Fin 5 → α) : LS.Formula α :=
  fmin (v 0) ⊓ fmin (v 1) ⊓ fmin (v 2) ⊓ fmin (v 3) ⊓ fmin (v 4)

/-- The atom `(g, v 0, v 1, v 2)` is an atom of the query. -/
def validF (g : Fin 6) (v : Fin 5 → α) : LS.Formula α :=
  fcl (side g) (v 0) ⊓
    (if akind g = 0 then fmin (v 1) ⊓ feq (v 2) (v 1)
     else if akind g = 1 then fsucc (v 1) (v 2) else fmax (v 1) ⊓ feq (v 2) (v 1))

/-- The domain of the atom-level tags. -/
def atomDomF (g : Fin 6) (v : Fin 5 → α) : LS.Formula α :=
  validF g v ⊓ fmin (v 3) ⊓ fmin (v 4)

/-- The variable index `(σ, v 3, v 4)` is at most the target of the argument `j`. -/
def leTargetF (g : Fin 6) (j : Fin 3) (σ : Fin 6) (v : Fin 5 → α) : LS.Formula α :=
  if σ < sortIdx (side g) (tspec (akind g) j).1 then ⊤
  else if σ = sortIdx (side g) (tspec (akind g) j).1 then
    flt (v 3) (v (c3 (tspec (akind g) j).2.1)) ⊔
      (feq (v 3) (v (c3 (tspec (akind g) j).2.1)) ⊓ fle (v 4) (v (c3 (tspec (akind g) j).2.2)))
  else ⊥

/-- The variable index `(σ, v 3, v 4)` is the target of the argument `j`. -/
def eqTargetF (g : Fin 6) (j : Fin 3) (σ : Fin 6) (v : Fin 5 → α) : LS.Formula α :=
  if σ = sortIdx (side g) (tspec (akind g) j).1 then
    feq (v 3) (v (c3 (tspec (akind g) j).2.1)) ⊓ feq (v 4) (v (c3 (tspec (akind g) j).2.2))
  else ⊥

/-- One case of the digit `i` of the relation name of a step atom. -/
def nameBitCase (g : Fin 6) (i : Fin 5) (v : Fin 5 → α) (p n : Bool) : LS.Formula α :=
  if (nm (side g) (stepIdx p n)).testBit i then
    fsgn p (fpos (side g) (v 0) (v (c3 (litc (akind g))))) ⊓
      fsgn n (fneg (side g) (v 0) (v (c3 (litc (akind g)))))
  else ⊥

/-- The digit `i` of the relation name of the atom is `1`. -/
def nameBitF (g : Fin 6) (i : Fin 5) (v : Fin 5 → α) : LS.Formula α :=
  if akind g = 2 then (if (nm (side g) 4).testBit i then ⊤ else ⊥) else
    nameBitCase g i v false false ⊔ nameBitCase g i v false true ⊔
      nameBitCase g i v true false ⊔ nameBitCase g i v true true

/-- The domain formulas. -/
def domF : Tg → LS.Formula (Fin 5)
  | .root => allMinF id
  | .cq _ => allMinF id
  | .cst u => if u.1 = [] then ⊥ else allMinF id
  | .atom _ g => atomDomF g id
  | .name _ g => atomDomF g id
  | .nbit _ g _ => atomDomF g id
  | .arg _ g j => if j.val < arity g then atomDomF g id else ⊥
  | .abit _ g j σ => if j.val < arity g then validF g id ⊓ leTargetF g j σ id else ⊥

/-- The kind of the nodes of a tag. -/
def kindOf : Tg → Kind
  | .root => .root
  | .cq k => if k then .cand else .qry
  | .cst u => u.label.kind
  | .atom _ _ => .atom
  | .name _ _ => .num
  | .nbit _ _ _ => .bit
  | .arg _ _ _ => .num
  | .abit _ _ _ _ => .bit

/-- The coordinates of the first argument. -/
def v0 {n : ℕ} [NeZero n] : Fin 5 → Fin n × Fin 5 := fun j => (0, j)
/-- The coordinates of the second argument. -/
def v1 : Fin 5 → Fin 2 × Fin 5 := fun j => (1, j)

/-- The first three coordinates agree. -/
def same3F : LS.Formula (Fin 2 × Fin 5) :=
  feq (0, 0) (1, 0) ⊓ feq (0, 1) (1, 1) ⊓ feq (0, 2) (1, 2)

/-- Lexicographic order on the first three coordinates. -/
def lex3F : LS.Formula (Fin 2 × Fin 5) :=
  flt (0, 0) (1, 0) ⊔ (feq (0, 0) (1, 0) ⊓ (flt (0, 1) (1, 1) ⊔
    (feq (0, 1) (1, 1) ⊓ flt (0, 2) (1, 2))))

/-- Lexicographic order on the last two coordinates. -/
def lex2F : LS.Formula (Fin 2 × Fin 5) :=
  flt (0, 3) (1, 3) ⊔ (feq (0, 3) (1, 3) ⊓ flt (0, 4) (1, 4))

/-- The formula of `one`. -/
def oneF : Tg → LS.Formula (Fin 1 × Fin 5)
  | .cst u => if u.label.val then ⊤ else ⊥
  | .nbit _ g i => nameBitF g i v0
  | .abit _ g j σ => eqTargetF g j σ v0
  | _ => ⊥

/-- The formula of `child`. -/
def childF : Tg → Tg → LS.Formula (Fin 2 × Fin 5)
  | .cq _, .root => ⊤
  | .cst u, .root => if u.1.length = 1 then ⊤ else ⊥
  | .cst u, .cst u' => if treeRel CT Rel.child ![u, u'] then ⊤ else ⊥
  | .atom k _, .cq k' => if k = k' then ⊤ else ⊥
  | .name k g, .atom k' g' => if k = k' ∧ g = g' then same3F else ⊥
  | .arg k g _, .atom k' g' => if k = k' ∧ g = g' then same3F else ⊥
  | .nbit k g _, .name k' g' => if k = k' ∧ g = g' then same3F else ⊥
  | .abit k g j _, .arg k' g' j' => if k = k' ∧ g = g' ∧ j = j' then same3F else ⊥
  | _, _ => ⊥

/-- The formula of `lt`. -/
def ltF : Tg → Tg → LS.Formula (Fin 2 × Fin 5)
  | .cq k, .cq k' => if k = false ∧ k' = true then ⊤ else ⊥
  | .cq k, .cst u => if k = false ∧ u.1.length = 1 then ⊤ else ⊥
  | .cst u, .cq k => if k = true ∧ u.1.length = 1 then ⊤ else ⊥
  | .cst u, .cst u' => if treeRel CT Rel.lt ![u, u'] then ⊤ else ⊥
  | .atom k g, .atom k' g' =>
    if k = k' then (if g < g' then ⊤ else if g = g' then lex3F else ⊥) else ⊥
  | .name k g, .arg k' g' _ => if k = k' ∧ g = g' then same3F else ⊥
  | .arg k g j, .arg k' g' j' => if k = k' ∧ g = g' ∧ j < j' then same3F else ⊥
  | .nbit k g i, .nbit k' g' i' => if k = k' ∧ g = g' ∧ i < i' then same3F else ⊥
  | .abit k g j σ, .abit k' g' j' σ' =>
    if k = k' ∧ g = g' ∧ j = j' then
      same3F ⊓ (if σ < σ' then ⊤ else if σ = σ' then lex2F else ⊥)
    else ⊥
  | _, _ => ⊥

/-- The interpretation. -/
def interp : RelFOInterpretation LS Lang Tg 5 where
  relFormula {n} R ts :=
    match n, R with
    | _, .kind k => if kindOf (ts 0) = k then ⊤ else ⊥
    | _, .one => oneF (ts 0)
    | _, .child => childF (ts 0) (ts 1)
    | _, .lt => ltF (ts 0) (ts 1)
  domFormula := domF

end Defs

end Red
