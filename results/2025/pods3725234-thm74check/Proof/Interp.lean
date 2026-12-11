import Spec
import DescriptiveComplexity.Problems.CliqueFamily
import DescriptiveComplexity.Ordered

/-!
# The interpretation of the reduction from the complement of Vertex Cover

From a linearly ordered marked graph `A` (`n` vertices, `q` marked vertices),
we interpret an instance of `k-Check Sufficient Reason({0,1}, D_H)`, with
`k = 2p + 1`. The universe is `Tg p × A²`. Components:

* `(vc, (x, x))`: the vertex block, one component per vertex `x` (free:
  not in `X`, and `x̄ = 1` there);
* `(padP i, (x, x))` for `x` marked, `i ∈ {0, 1}`: `2q` padding components;
* `(padQ, (x, x))`: `n` padding components;
* `(idc t, w)` for each vector `(vec t, w)`: one private component per vector,
  where only that vector has a `1`.

All components but the vertex block are in `X`, with `x̄ = 0` there.
Vectors:

* `(vec (neg h), (u, v))` for each edge `u ≠ v`, `h < p + 1`: negative, with a
  `1` on the vertex components of `u` and `v` and on the `padP` block;
* `(vec posA, (m, m))`, `m` the least element: positive, with a `1` on the
  `padP` block;
* `(vec (posB h), (m, m))`, `h < p`: positive, with a `1` on the vertex block
  and on the `padQ` block.

This is the construction of the paper's proof of Theorem 7.4, where the padding
blocks are fixed by `X` (so that `2q − n` is replaced by the two blocks of sizes
`2q` and `n`), the gadget block `β̄` is replaced by the private components, and
the `(k + 1)/2` canonical vectors `ᾱ_h` by `p + 1` copies of each vector.
-/

namespace VCRed

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The ordered expansion of the vocabulary of marked graphs. -/
abbrev mgOrd : Language := Language.markedGraph.sum Language.order

/-- Adjacency, in the ordered expansion. -/
abbrev adjSym : mgOrd.Relations 2 := Sum.inl mgAdj

/-- The mark, in the ordered expansion. -/
abbrev markSym : mgOrd.Relations 1 := Sum.inl mgMarked

/-- The tags of vectors. -/
inductive VT (p : ℕ) : Type
  | neg (h : Fin (p + 1))
  | posA
  | posB (h : Fin p)
  deriving DecidableEq, Fintype

/-- The tags of the interpretation. -/
inductive Tg (p : ℕ) : Type
  | vc
  | padP (i : Bool)
  | padQ
  | vec (t : VT p)
  | idc (t : VT p)
  deriving DecidableEq, Fintype

instance (p : ℕ) : Nonempty (Tg p) := ⟨.vc⟩

/-! ### Formulas -/

section Formulas

variable {α : Type}

/-- Equality of two variables. -/
def eqF (a b : α) : mgOrd.Formula α := Term.equal (Term.var a) (Term.var b)

/-- Adjacency. -/
def adjF (a b : α) : mgOrd.Formula α :=
  Relations.formula₂ adjSym (Term.var a) (Term.var b)

/-- Marked. -/
def markF (a : α) : mgOrd.Formula α :=
  Relations.formula₁ markSym (Term.var a)

/-- The least element. -/
def minF (a : α) : mgOrd.Formula α :=
  BoundedFormula.all
    (Relations.boundedFormula₂ (leSymb : mgOrd.Relations 2) (Term.var (Sum.inl a))
      (Term.var (Sum.inr 0)))

variable {p : ℕ} {n : ℕ}

/-- The tuple at argument `i` is a vector of tag `t`. -/
def vecF (t : VT p) (i : Fin n) : mgOrd.Formula (Fin n × Fin 2) :=
  match t with
  | .neg _ => ∼(eqF (i, 0) (i, 1)) ⊓ adjF (i, 0) (i, 1)
  | .posA => eqF (i, 0) (i, 1) ⊓ minF (i, 0)
  | .posB _ => eqF (i, 0) (i, 1) ⊓ minF (i, 0)

/-- The element at argument `i`, of tag `t`, is a component. -/
def compF (i : Fin n) : Tg p → mgOrd.Formula (Fin n × Fin 2)
  | .vc => eqF (i, 0) (i, 1)
  | .padP _ => eqF (i, 0) (i, 1) ⊓ markF (i, 0)
  | .padQ => eqF (i, 0) (i, 1)
  | .vec _ => ⊥
  | .idc t => vecF t i

/-- `isPos`. -/
def posF : Tg p → mgOrd.Formula (Fin 1 × Fin 2)
  | .vec .posA => vecF (VT.posA : VT p) 0
  | .vec (.posB h) => vecF (VT.posB h) 0
  | _ => ⊥

/-- `isNeg`. -/
def negF : Tg p → mgOrd.Formula (Fin 1 × Fin 2)
  | .vec (.neg h) => vecF (.neg h) 0
  | _ => ⊥

/-- `xOne`. -/
def xOneF : Tg p → mgOrd.Formula (Fin 1 × Fin 2)
  | .vc => ⊤
  | _ => ⊥

/-- `inX`. -/
def inXF : Tg p → mgOrd.Formula (Fin 1 × Fin 2)
  | .vc => ⊥
  | .vec _ => ⊥
  | t => compF 0 t

/-- `one v c`, by the tags of `v` and `c`. -/
def oneF : Tg p → Tg p → mgOrd.Formula (Fin 2 × Fin 2)
  | .vec (.neg _), .vc => eqF (1, 0) (0, 0) ⊔ eqF (1, 0) (0, 1)
  | .vec (.neg _), .padP _ => ⊤
  | .vec .posA, .padP _ => ⊤
  | .vec (.posB _), .vc => ⊤
  | .vec (.posB _), .padQ => ⊤
  | .vec t, .idc t' => if t = t' then eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (1, 1) else ⊥
  | _, _ => ⊥

end Formulas

/-- The interpretation. -/
noncomputable def interp (p : ℕ) :
    FOInterpretation mgOrd Language.sufficientReason (Tg p) 2 where
  relFormula {n} R :=
    match n, R with
    | _, .isPos => fun t => posF (t 0)
    | _, .isNeg => fun t => negF (t 0)
    | _, .comp => fun t => compF 0 (t 0)
    | _, .xOne => fun t => xOneF (t 0)
    | _, .inX => fun t => inXF (t 0)
    | _, .one => fun t => oneF (t 0) (t 1)
    | _, .defd => fun t => compF 1 (t 1)

/-! ### Semantic predicates -/

section Semantics

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] {p : ℕ}

/-- The tuple `w` is a vector of tag `t`. -/
def VecP (t : VT p) (w : Fin 2 → A) : Prop :=
  match t with
  | .neg _ => w 0 ≠ w 1 ∧ MGAdj (w 0) (w 1)
  | .posA => w 0 = w 1 ∧ ∀ y, w 0 ≤ y
  | .posB _ => w 0 = w 1 ∧ ∀ y, w 0 ≤ y

/-- Components. -/
def CompC : Tg p → (Fin 2 → A) → Prop
  | .vc, w => w 0 = w 1
  | .padP _, w => w 0 = w 1 ∧ MGMarked (w 0)
  | .padQ, w => w 0 = w 1
  | .vec _, _ => False
  | .idc t, w => VecP t w

/-- Positive vectors. -/
def PosC : Tg p → (Fin 2 → A) → Prop
  | .vec .posA, w => VecP (VT.posA : VT p) w
  | .vec (.posB h), w => VecP (.posB h) w
  | _, _ => False

/-- Negative vectors. -/
def NegC : Tg p → (Fin 2 → A) → Prop
  | .vec (.neg h), w => VecP (.neg h) w
  | _, _ => False

/-- `x̄` has a `1` (on the vertex block). -/
def XOneC : Tg p → (Fin 2 → A) → Prop
  | .vc, _ => True
  | _, _ => False

/-- `X`: the components outside the vertex block. -/
def InXC : Tg p → (Fin 2 → A) → Prop
  | .vc, _ => False
  | .vec _, _ => False
  | t, w => CompC t w

/-- The bits of the vectors. -/
def OneC : Tg p → (Fin 2 → A) → Tg p → (Fin 2 → A) → Prop
  | .vec (.neg _), w, .vc, c => c 0 = w 0 ∨ c 0 = w 1
  | .vec (.neg _), _, .padP _, _ => True
  | .vec .posA, _, .padP _, _ => True
  | .vec (.posB _), _, .vc, _ => True
  | .vec (.posB _), _, .padQ, _ => True
  | .vec t, w, .idc t', c => t = t' ∧ w 0 = c 0 ∧ w 1 = c 1
  | _, _, _, _ => False

end Semantics

/-! ### Realization -/

section Realize

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] {p : ℕ}

@[simp] theorem realize_eqF {α : Type} (a b : α) (v : α → A) :
    (eqF a b).Realize v ↔ v a = v b := by
  simp [eqF]

@[simp] theorem realize_adjF {α : Type} (a b : α) (v : α → A) :
    (adjF a b).Realize v ↔ MGAdj (v a) (v b) := by
  rw [adjF, Formula.realize_rel₂]
  exact Iff.rfl

@[simp] theorem realize_markF {α : Type} (a : α) (v : α → A) :
    (markF a).Realize v ↔ MGMarked (v a) := by
  rw [markF, Formula.realize_rel₁]
  exact Iff.rfl

@[simp] theorem realize_minF {α : Type} (a : α) (v : α → A) :
    (minF a).Realize v ↔ ∀ y, v a ≤ y := by
  simp [minF, Formula.Realize, Fin.snoc]

theorem realize_vecF {n : ℕ} (t : VT p) (i : Fin n) (v : Fin n × Fin 2 → A) :
    (vecF t i).Realize v ↔ VecP t (fun j => v (i, j)) := by
  cases t <;> simp [vecF, VecP]

theorem realize_compF {n : ℕ} (i : Fin n) (t : Tg p) (v : Fin n × Fin 2 → A) :
    (compF i t).Realize v ↔ CompC t (fun j => v (i, j)) := by
  cases t <;> simp [compF, CompC, realize_vecF]

theorem realize_posF (t : Tg p) (v : Fin 1 × Fin 2 → A) :
    (posF t).Realize v ↔ PosC t (fun j => v (0, j)) := by
  rcases t with _ | _ | _ | (_ | _ | _) | _ <;> simp [posF, PosC, realize_vecF]

theorem realize_negF (t : Tg p) (v : Fin 1 × Fin 2 → A) :
    (negF t).Realize v ↔ NegC t (fun j => v (0, j)) := by
  rcases t with _ | _ | _ | (_ | _ | _) | _ <;> simp [negF, NegC, realize_vecF]

theorem realize_xOneF (t : Tg p) (v : Fin 1 × Fin 2 → A) :
    (xOneF t).Realize v ↔ XOneC t (fun j => v (0, j)) := by
  rcases t with _ | _ | _ | _ | _ <;> simp [xOneF, XOneC]

theorem realize_inXF (t : Tg p) (v : Fin 1 × Fin 2 → A) :
    (inXF t).Realize v ↔ InXC t (fun j => v (0, j)) := by
  rcases t with _ | _ | _ | _ | _ <;> simp [inXF, InXC, realize_compF]

theorem realize_oneF (t t' : Tg p) (v : Fin 2 × Fin 2 → A) :
    (oneF t t').Realize v ↔ OneC t (fun j => v (0, j)) t' (fun j => v (1, j)) := by
  rcases t with _ | _ | _ | (_ | _ | _) | _ <;>
  rcases t' with _ | _ | _ | (_ | _ | _) | _ <;>
  first
    | (simp [oneF, OneC]; done)
    | (simp only [oneF, OneC]; split_ifs <;> simp_all [eq_comm])

end Realize

section MapRel

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] {p : ℕ}

theorem map_pos (x : (interp p).Map A) : SRIsPos x ↔ PosC x.1 x.2 := by
  change ((interp p).relFormula _ _).Realize _ ↔ _
  simp only [interp]
  rw [realize_posF]
  rfl

theorem map_neg (x : (interp p).Map A) : SRIsNeg x ↔ NegC x.1 x.2 := by
  change ((interp p).relFormula _ _).Realize _ ↔ _
  simp only [interp]
  rw [realize_negF]
  rfl

theorem map_comp (x : (interp p).Map A) : SRComp x ↔ CompC x.1 x.2 := by
  change ((interp p).relFormula _ _).Realize _ ↔ _
  simp only [interp]
  rw [realize_compF]
  rfl

theorem map_xOne (x : (interp p).Map A) : SRXOne x ↔ XOneC x.1 x.2 := by
  change ((interp p).relFormula _ _).Realize _ ↔ _
  simp only [interp]
  rw [realize_xOneF]
  rfl

theorem map_inX (x : (interp p).Map A) : SRInX x ↔ InXC x.1 x.2 := by
  change ((interp p).relFormula _ _).Realize _ ↔ _
  simp only [interp]
  rw [realize_inXF]
  rfl

theorem map_one (x y : (interp p).Map A) : SROne x y ↔ OneC x.1 x.2 y.1 y.2 := by
  change ((interp p).relFormula _ _).Realize _ ↔ _
  simp only [interp]
  rw [realize_oneF]
  rfl

theorem map_defd (x y : (interp p).Map A) : SRDefd x y ↔ CompC y.1 y.2 := by
  change ((interp p).relFormula _ _).Realize _ ↔ _
  simp only [interp]
  rw [realize_compF]
  rfl

end MapRel

end VCRed
