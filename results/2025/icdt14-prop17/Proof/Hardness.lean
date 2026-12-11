import Spec
import Proof.Arith
import DescriptiveComplexity.Problems.ExactCover
import DescriptiveComplexity.Padding

/-!
# NP-hardness: a reduction from Exact Cover

The reduction of the paper (Proposition 17, case 1, from exact cover by 3-sets)
generalized to Exact Cover with sets of arbitrary size. Given a set system
(ground elements `x`, sets `s`, incidence `x ∈ s`), the instance has

* one attribute;
* a point `E x` per ground element, a point `S s` per set, and two dummy points
  `D0`, `D1`;
* the distance `1` between `E x` and `S s` when `x ∈ s`, and between `D0` and
  `D1`; the distance `2` between any two other distinct points (a metric);
* the threshold `τ = 1`;
* one cell per ground element, with value `E x`, and a dummy cell with value
  `D0`;
* the coincidence constraint: `Γ(E x) = Γ(D0) = {(0)}`, `Γ(S s) = {(0), (|s|)}`,
  `Γ(D1) = {(0), (1)}`.

The dummy cell makes the database inconsistent even when there is no ground
element, and is always repaired by moving it to `D1`. A cell of `x` must leave
`E x` and can only reach a set `S s` with `x ∈ s`; a set receives either none or
all of its elements. So a repair is an exact cover.
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace RepairProof.Hard

/-- The kinds of points: ground elements, sets, and the two dummies. -/
inductive PK
  | el | st | d0 | d1
  deriving DecidableEq

instance : Fintype PK := ⟨{.el, .st, .d0, .d1}, by intro x; cases x <;> simp⟩

/-- The tags of the interpretation. -/
inductive HTag
  | attr
  | pt (k : PK)
  | cell
  | dcell
  | p0
  | pf
  | p1
  | dist (k k' : PK)
  | thr
  | pos (b : Bool)
  deriving DecidableEq

/-- An injective code of the tags. -/
def HTag.code : HTag → Fin 10 × PK × PK × Bool
  | .attr => (0, .el, .el, false)
  | .pt k => (1, k, .el, false)
  | .cell => (2, .el, .el, false)
  | .dcell => (3, .el, .el, false)
  | .p0 => (4, .el, .el, false)
  | .pf => (5, .el, .el, false)
  | .p1 => (6, .el, .el, false)
  | .dist k k' => (7, k, k', false)
  | .thr => (8, .el, .el, false)
  | .pos b => (9, .el, .el, b)

theorem HTag.code_injective : Function.Injective HTag.code := by
  intro a b h
  cases a <;> cases b <;> simp_all [HTag.code]

instance : Finite HTag := Finite.of_injective _ HTag.code_injective

instance : Nonempty HTag := ⟨HTag.attr⟩

/-- The ordered expansion of the language of set systems. -/
abbrev SO : Language := Language.setSystem.sum Language.order

/-- The symbol for ground elements in the ordered expansion. -/
abbrev elemSym : SO.Relations 1 := Sum.inl ssElem
/-- The symbol for sets in the ordered expansion. -/
abbrev famSym : SO.Relations 1 := Sum.inl ssFam
/-- The symbol for incidence in the ordered expansion. -/
abbrev memSym : SO.Relations 2 := Sum.inl ssMem

section Builders

variable {α : Type}

/-- `x` is a ground element. -/
def elemF (x : α) : SO.Formula α := Relations.formula₁ elemSym (Term.var x)
/-- `x` is a set of the family. -/
def famF (x : α) : SO.Formula α := Relations.formula₁ famSym (Term.var x)
/-- `x` belongs to `s`. -/
def memF (x s : α) : SO.Formula α := Relations.formula₂ memSym (Term.var x) (Term.var s)
/-- Equality. -/
def eqF (x y : α) : SO.Formula α := Term.equal (Term.var x) (Term.var y)
/-- `x` is the minimum. -/
noncomputable def mnF (x : α) : SO.Formula α := botF (L := Language.setSystem) x

/-- The index `a` is valid for a point of kind `k`. -/
noncomputable def okF : PK → α → SO.Formula α
  | .el, a => elemF a
  | .st, a => famF a
  | .d0, a => mnF a
  | .d1, a => mnF a

/-- The point of kind `k` with coordinates `(a, b)`. -/
noncomputable def ptF (k : PK) (a b : α) : SO.Formula α := okF k a ⊓ mnF b

/-- Both coordinates are the minimum. -/
noncomputable def mmF (a b : α) : SO.Formula α := mnF a ⊓ mnF b

/-- Adjacency of the points of kinds `k`, `k'` and indices `a`, `b`. -/
noncomputable def adjF : PK → PK → α → α → SO.Formula α
  | .el, .st, a, b => memF a b
  | .st, .el, a, b => memF b a
  | .d0, .d1, _, _ => ⊤
  | .d1, .d0, _, _ => ⊤
  | _, _, _, _ => ⊥

/-- The points of kinds `k`, `k'` and indices `a`, `b` are the same. -/
noncomputable def sameF (k k' : PK) (a b : α) : SO.Formula α := if k = k' then eqF a b else ⊥

/-- The tags of the arguments are `pat`, and `φ` holds. -/
noncomputable def patF {n : ℕ} (t pat : Fin n → HTag) (φ : SO.Formula α) : SO.Formula α :=
  if t = pat then φ else ⊥

end Builders

/-! ### The defining formulas -/

/-- Coordinate `j` of argument `i`. -/
abbrev cd {n : ℕ} (i : Fin n) (j : Fin 2) : Fin n × Fin 2 := (i, j)

noncomputable def attrR (t : Fin 1 → HTag) : SO.Formula (Fin 1 × Fin 2) :=
  patF t ![.attr] (mmF (cd 0 0) (cd 0 1))

noncomputable def pointR (t : Fin 1 → HTag) : SO.Formula (Fin 1 × Fin 2) :=
  Formula.iSup fun k : PK => patF t ![.pt k] (ptF k (cd 0 0) (cd 0 1))

noncomputable def cellR (t : Fin 1 → HTag) : SO.Formula (Fin 1 × Fin 2) :=
  patF t ![.cell] (ptF .el (cd 0 0) (cd 0 1)) ⊔ patF t ![.dcell] (mmF (cd 0 0) (cd 0 1))

noncomputable def labelR (t : Fin 2 → HTag) : SO.Formula (Fin 2 × Fin 2) :=
  patF t ![.cell, .attr] (ptF .el (cd 0 0) (cd 0 1) ⊓ mmF (cd 1 0) (cd 1 1)) ⊔
    patF t ![.dcell, .attr] (mmF (cd 0 0) (cd 0 1) ⊓ mmF (cd 1 0) (cd 1 1))

noncomputable def valR (t : Fin 2 → HTag) : SO.Formula (Fin 2 × Fin 2) :=
  patF t ![.cell, .pt .el] (ptF .el (cd 0 0) (cd 0 1) ⊓ (eqF (cd 1 0) (cd 0 0) ⊓ mnF (cd 1 1))) ⊔
    patF t ![.dcell, .pt .d0] (mmF (cd 0 0) (cd 0 1) ⊓ mmF (cd 1 0) (cd 1 1))

noncomputable def profR (t : Fin 2 → HTag) : SO.Formula (Fin 2 × Fin 2) :=
  (Formula.iSup fun k : PK => patF t ![.pt k, .p0] (ptF k (cd 0 0) (cd 0 1) ⊓ mmF (cd 1 0) (cd 1 1))) ⊔
    (patF t ![.pt .st, .pf] (ptF .st (cd 0 0) (cd 0 1) ⊓ (eqF (cd 1 0) (cd 0 0) ⊓ mnF (cd 1 1))) ⊔
      patF t ![.pt .d1, .p1] (mmF (cd 0 0) (cd 0 1) ⊓ mmF (cd 1 0) (cd 1 1)))

noncomputable def unitR (t : Fin 3 → HTag) : SO.Formula (Fin 3 × Fin 2) :=
  patF t ![.pf, .attr, .pt .el] (ptF .st (cd 0 0) (cd 0 1) ⊓ (mmF (cd 1 0) (cd 1 1) ⊓
      (ptF .el (cd 2 0) (cd 2 1) ⊓ memF (cd 2 0) (cd 0 0)))) ⊔
    patF t ![.p1, .attr, .pt .d1] (mmF (cd 0 0) (cd 0 1) ⊓ (mmF (cd 1 0) (cd 1 1) ⊓
      mmF (cd 2 0) (cd 2 1)))

noncomputable def distR (t : Fin 3 → HTag) : SO.Formula (Fin 3 × Fin 2) :=
  Formula.iSup fun kk : PK × PK => patF t ![.pt kk.1, .pt kk.2, .dist kk.1 kk.2]
    (ptF kk.1 (cd 0 0) (cd 0 1) ⊓ (ptF kk.2 (cd 1 0) (cd 1 1) ⊓
      (eqF (cd 2 0) (cd 0 0) ⊓ eqF (cd 2 1) (cd 1 0))))

noncomputable def thrR (t : Fin 1 → HTag) : SO.Formula (Fin 1 × Fin 2) :=
  patF t ![.thr] (mmF (cd 0 0) (cd 0 1))

noncomputable def numR (t : Fin 2 → HTag) : SO.Formula (Fin 2 × Fin 2) :=
  (Formula.iSup fun kk : PK × PK =>
    patF t ![.dist kk.1 kk.2, .pos false] (adjF kk.1 kk.2 (cd 0 0) (cd 0 1)) ⊔
      patF t ![.dist kk.1 kk.2, .pos true]
        (∼(sameF kk.1 kk.2 (cd 0 0) (cd 0 1)) ⊓ ∼(adjF kk.1 kk.2 (cd 0 0) (cd 0 1)))) ⊔
    patF t ![.thr, .pos false] ⊤

noncomputable def denR (t : Fin 2 → HTag) : SO.Formula (Fin 2 × Fin 2) :=
  (Formula.iSup fun kk : PK × PK => patF t ![.dist kk.1 kk.2, .pos false] ⊤) ⊔
    patF t ![.thr, .pos false] ⊤

noncomputable def posnR (t : Fin 1 → HTag) : SO.Formula (Fin 1 × Fin 2) :=
  Formula.iSup fun b : Bool => patF t ![.pos b] (mmF (cd 0 0) (cd 0 1))

noncomputable def leR (t : Fin 2 → HTag) : SO.Formula (Fin 2 × Fin 2) :=
  Formula.iSup fun bb : Bool × Bool => if bb.1 ≤ bb.2 then patF t ![.pos bb.1, .pos bb.2] ⊤ else ⊥

/-- The interpretation of a repair instance in a set system. -/
noncomputable def interp : FOInterpretation SO Spec.L HTag 2 where
  relFormula {n} R :=
    match n, R with
    | _, .attr => attrR
    | _, .point => pointR
    | _, .cell => cellR
    | _, .label => labelR
    | _, .val => valR
    | _, .prof => profR
    | _, .unit => unitR
    | _, .dist => distR
    | _, .thr => thrR
    | _, .neg => fun _ => ⊥
    | _, .num => numR
    | _, .den => denR
    | _, .posn => posnR
    | _, .le => leR

end RepairProof.Hard
