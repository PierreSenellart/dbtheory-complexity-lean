import Spec
import DescriptiveComplexity.Problems.Qbf
import DescriptiveComplexity.Relativized

/-!
# A framework for first-order interpretations producing encoded CRPQs

A `Gadget` describes, by first-order formulas over a quantified Boolean
formula (with a linear order), a Boolean CRPQ whose variables, atoms and
letters are indexed by kinds and triples of elements. The interpretation
`Gadget.interp` builds from it a structure of the vocabulary `crpqMin` of
`Spec.lean`: one disjunct, its variables, its atoms (each labelled by a single
disjunction of one or two letters), their factors and occurrences, the
letters, and one unit of the bound `k` per atom of `δ₁`. Every variable of
`δ₁` (`d1`) automatically receives a marker letter and a marker self-loop.

Each element is a tag together with three coordinates; a kind of arity `r`
uses its first `r` coordinates, the others are pinned to the minimum of the
order. Domains are cut out by the domain formulas of the relativized
interpretation.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace PF

/-- The ordered vocabulary of quantified Boolean formulas with two blocks. -/
abbrev Lq : Language := (Language.qbf 2).sum Language.order

/-- The symbol for clauses in the ordered expansion. -/
abbrev clSym : Lq.Relations 1 := Sum.inl qbfIsClause
/-- The symbol for positive occurrences in the ordered expansion. -/
abbrev posSym : Lq.Relations 2 := Sum.inl qbfPosIn
/-- The symbol for negative occurrences in the ordered expansion. -/
abbrev negSym : Lq.Relations 2 := Sum.inl qbfNegIn
/-- The symbol for the blocks in the ordered expansion. -/
abbrev blkSym (i : Fin 2) : Lq.Relations 1 := Sum.inl (qbfBlock i)

/-! ## Formula builders -/

section Builders

variable {α : Type}

/-- `c` is a clause. -/
def clF (c : α) : Lq.Formula α := Relations.formula₁ clSym (Term.var c)

/-- `x` occurs positively in `c`. -/
def posF (c x : α) : Lq.Formula α :=
  Relations.formula₂ posSym (Term.var c) (Term.var x)

/-- `x` occurs negatively in `c`. -/
def negF (c x : α) : Lq.Formula α :=
  Relations.formula₂ negSym (Term.var c) (Term.var x)

/-- `x` is in block `i`. -/
def blkF (i : Fin 2) (x : α) : Lq.Formula α :=
  Relations.formula₁ (blkSym i) (Term.var x)

/-- `x = y`. -/
def eqF (x y : α) : Lq.Formula α := Term.equal (Term.var x) (Term.var y)

/-- `x ≤ y`. -/
def leF (x y : α) : Lq.Formula α := Relations.formula₂ leSymb (Term.var x) (Term.var y)

/-- `x < y`. -/
def ltF (x y : α) : Lq.Formula α := leF x y ⊓ ∼(eqF x y)

/-- `x` is the minimum. -/
def minF (x : α) : Lq.Formula α :=
  BoundedFormula.all (Relations.boundedFormula₂ leSymb (Term.var (Sum.inl x)) (Term.var (Sum.inr 0)))

/-- A Boolean constant. -/
def boolF (b : Bool) : Lq.Formula α := if b then ⊤ else ⊥

/-- `p → φ`, for a decidable Lean proposition `p`. -/
def condF (p : Prop) [Decidable p] (φ : Lq.Formula α) : Lq.Formula α := if p then φ else ⊤

end Builders

section Realize

variable {A : Type} [(Language.qbf 2).Structure A] [LinearOrder A] {α : Type} {v : α → A}

/-- `c` is a clause. -/
def QCl (c : A) : Prop := RelMap (qbfIsClause (k := 2)) ![c]
/-- `x` occurs positively in `c`. -/
def QPos (c x : A) : Prop := RelMap (qbfPosIn (k := 2)) ![c, x]
/-- `x` occurs negatively in `c`. -/
def QNeg (c x : A) : Prop := RelMap (qbfNegIn (k := 2)) ![c, x]
/-- `x` is in block `i`. -/
def QBlk (i : Fin 2) (x : A) : Prop := RelMap (qbfBlock i) ![x]

@[simp] theorem realize_clF {c : α} : (clF c).Realize v ↔ QCl (v c) := by
  rw [clF, Formula.realize_rel₁]; exact Iff.rfl

@[simp] theorem realize_posF {c x : α} : (posF c x).Realize v ↔ QPos (v c) (v x) := by
  rw [posF, Formula.realize_rel₂]; exact Iff.rfl

@[simp] theorem realize_negF {c x : α} : (negF c x).Realize v ↔ QNeg (v c) (v x) := by
  rw [negF, Formula.realize_rel₂]; exact Iff.rfl

@[simp] theorem realize_blkF {i : Fin 2} {x : α} : (blkF i x).Realize v ↔ QBlk i (v x) := by
  rw [blkF, Formula.realize_rel₁]; exact Iff.rfl

@[simp] theorem realize_eqF {x y : α} : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp] theorem realize_leF {x y : α} : (leF x y).Realize v ↔ v x ≤ v y := by
  simp [leF, Formula.realize_rel₂]

@[simp] theorem realize_ltF {x y : α} : (ltF x y).Realize v ↔ v x < v y := by
  simp [ltF, lt_iff_le_and_ne]

@[simp] theorem realize_minF {x : α} : (minF x).Realize v ↔ ∀ y, v x ≤ y := by
  simp only [minF, Formula.Realize, BoundedFormula.realize_all]
  simp [BoundedFormula.realize_rel₂, Fin.snoc]

@[simp] theorem realize_boolF {b : Bool} : (boolF (α := α) b).Realize v ↔ b = true := by
  cases b <;> simp [boolF]

@[simp] theorem realize_condF {p : Prop} [Decidable p] {φ : Lq.Formula α} :
    (condF p φ).Realize v ↔ (p → φ.Realize v) := by
  unfold condF; split_ifs with h <;> simp [h]

end Realize

/-! ## Gadgets -/

/-- Coordinate selections: the `i`-th coordinate of the referenced element is
the `σ i`-th coordinate of the referencing one. -/
abbrev Sel := Fin 3 → Fin 3

/-- The description of a Boolean CRPQ `δ₁ ∧ γ₂` by kinds of variables, atoms
and letters. -/
structure Gadget (VK AK LK : Type) where
  /-- Arity of the variable kinds. -/
  var_ar : VK → ℕ
  /-- Arity of the atom kinds. -/
  atom_ar : AK → ℕ
  /-- Arity of the letter kinds. -/
  let_ar : LK → ℕ
  /-- Domain of the variable kinds. -/
  vdom : VK → Lq.Formula (Fin 3)
  /-- Domain of the atom kinds. -/
  adom : AK → Lq.Formula (Fin 3)
  /-- Domain of the letter kinds. -/
  ldom : LK → Lq.Formula (Fin 3)
  /-- The variable kinds of `δ₁`. -/
  d1 : VK → Bool
  /-- Source of an atom. -/
  src : AK → VK × Sel
  /-- Target of an atom. -/
  tgt : AK → VK × Sel
  /-- First letter of an atom. -/
  l1 : AK → LK × Sel
  /-- Optional second letter of an atom. -/
  l2 : AK → Option (LK × Sel)

/-- The tags of the interpretation. Atoms and letters are those of the gadget
(`inl`) and the marker loops and letters of the variables of `δ₁` (`inr`). -/
inductive Tag (VK AK LK : Type) where
  | letter (l : LK ⊕ VK)
  | kunit (a : AK ⊕ VK)
  | disj
  | var (v : VK)
  | atom (a : AK ⊕ VK)
  | fac (a : AK ⊕ VK)
  | occ (a : AK ⊕ VK) (b : Bool)
  deriving DecidableEq

section Tags

variable {VK AK LK : Type}

/-- Tags as a sum type, for finiteness. -/
def Tag.toSum : Tag VK AK LK →
    (LK ⊕ VK) ⊕ (AK ⊕ VK) ⊕ Unit ⊕ VK ⊕ (AK ⊕ VK) ⊕ (AK ⊕ VK) ⊕ ((AK ⊕ VK) × Bool)
  | .letter l => .inl l
  | .kunit a => .inr (.inl a)
  | .disj => .inr (.inr (.inl ()))
  | .var v => .inr (.inr (.inr (.inl v)))
  | .atom a => .inr (.inr (.inr (.inr (.inl a))))
  | .fac a => .inr (.inr (.inr (.inr (.inr (.inl a)))))
  | .occ a b => .inr (.inr (.inr (.inr (.inr (.inr (a, b))))))

theorem Tag.toSum_injective : Function.Injective (Tag.toSum (VK := VK) (AK := AK) (LK := LK)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [Tag.toSum]

instance [Finite VK] [Finite AK] [Finite LK] : Finite (Tag VK AK LK) :=
  Finite.of_injective _ Tag.toSum_injective

instance [Nonempty VK] : Nonempty (Tag VK AK LK) := ⟨.disj⟩

/-- The sort of a tag. -/
def Tag.sort : Tag VK AK LK → Fin 9
  | .letter _ => 0
  | .kunit _ => 1
  | .disj => 2
  | .var _ => 3
  | .atom _ => 5
  | .fac _ => 6
  | .occ _ _ => 7

end Tags

namespace Gadget

noncomputable section

variable {VK AK LK : Type} [DecidableEq VK] [DecidableEq AK] [DecidableEq LK]
  (G : Gadget VK AK LK)

/-- Arity of an atom, marker loops included. -/
def aar : AK ⊕ VK → ℕ
  | .inl a => G.atom_ar a
  | .inr v => G.var_ar v

/-- Arity of a letter, marker letters included. -/
def lar : LK ⊕ VK → ℕ
  | .inl l => G.let_ar l
  | .inr v => G.var_ar v

/-- Domain of an atom, marker loops included. -/
def aDom : AK ⊕ VK → Lq.Formula (Fin 3)
  | .inl a => G.adom a
  | .inr v => G.vdom v ⊓ boolF (G.d1 v)

/-- Domain of a letter, marker letters included. -/
def lDom : LK ⊕ VK → Lq.Formula (Fin 3)
  | .inl l => G.ldom l
  | .inr v => G.vdom v ⊓ boolF (G.d1 v)

/-- Source of an atom. -/
def aSrc : AK ⊕ VK → VK × Sel
  | .inl a => G.src a
  | .inr v => (v, id)

/-- Target of an atom. -/
def aTgt : AK ⊕ VK → VK × Sel
  | .inl a => G.tgt a
  | .inr v => (v, id)

/-- The letters of an atom. -/
def aLet : AK ⊕ VK → Bool → Option ((LK ⊕ VK) × Sel)
  | .inl a, false => some (.inl (G.l1 a).1, (G.l1 a).2)
  | .inl a, true => (G.l2 a).map fun p => (.inl p.1, p.2)
  | .inr v, false => some (.inr v, id)
  | .inr _, true => none

/-- The atom belongs to `δ₁`. -/
def isD1 : AK ⊕ VK → Bool
  | .inl a => G.d1 (G.src a).1
  | .inr _ => true

/-- Coordinates from the `r`-th on are the minimum. -/
def canonF (r : ℕ) : Lq.Formula (Fin 3) := Formula.iInf fun i : Fin 3 => condF (r ≤ i.val) (minF i)

/-- The domain formula of a tag. -/
def domF : Tag VK AK LK → Lq.Formula (Fin 3)
  | .letter l => canonF (G.lar l) ⊓ G.lDom l
  | .kunit a => canonF (G.aar a) ⊓ G.aDom a ⊓ boolF (G.isD1 a)
  | .disj => canonF 0
  | .var v => canonF (G.var_ar v) ⊓ G.vdom v
  | .atom a => canonF (G.aar a) ⊓ G.aDom a
  | .fac a => canonF (G.aar a) ⊓ G.aDom a
  | .occ a b => canonF (G.aar a) ⊓ G.aDom a ⊓ boolF (G.aLet a b).isSome

/-- The referenced element has the selected coordinates. -/
def selF (σ : Sel) (r : ℕ) : Lq.Formula (Fin 2 × Fin 3) :=
  Formula.iInf fun i : Fin 3 => condF (i.val < r) (eqF (1, i) (0, σ i))

/-- Same coordinates. -/
def eqAllF : Lq.Formula (Fin 2 × Fin 3) := Formula.iInf fun i : Fin 3 => eqF (0, i) (1, i)

/-- Lexicographic order of coordinates. -/
def lexF : Lq.Formula (Fin 2 × Fin 3) :=
  ltF (0, 0) (1, 0) ⊔ (eqF (0, 0) (1, 0) ⊓ (ltF (0, 1) (1, 1) ⊔
    (eqF (0, 1) (1, 1) ⊓ ltF (0, 2) (1, 2))))

/-- The rank of a tag in a fixed enumeration. -/
noncomputable def rank [Fintype VK] [Fintype AK] [Fintype LK] (t : Tag VK AK LK) : ℕ :=
  haveI : Fintype (Tag VK AK LK) := Fintype.ofFinite _
  (Fintype.equivFin (Tag VK AK LK) t).val

omit [DecidableEq VK] [DecidableEq AK] [DecidableEq LK] in
theorem rank_injective [Fintype VK] [Fintype AK] [Fintype LK] :
    Function.Injective (rank (VK := VK) (AK := AK) (LK := LK)) := by
  intro x y h
  unfold rank at h
  exact (@Fintype.equivFin _ (Fintype.ofFinite _)).injective (Fin.ext h)

/-- The order. -/
noncomputable def ordF [Fintype VK] [Fintype AK] [Fintype LK] (t₁ t₂ : Tag VK AK LK) :
    Lq.Formula (Fin 2 × Fin 3) :=
  if rank t₁ < rank t₂ then ⊤ else if t₁ = t₂ then lexF else ⊥

/-- Ownership. -/
def ownF : Tag VK AK LK → Tag VK AK LK → Lq.Formula (Fin 2 × Fin 3)
  | .var _, .disj => ⊤
  | .atom _, .disj => ⊤
  | .fac a, .atom a' => if a = a' then eqAllF else ⊥
  | .occ a _, .fac a' => if a = a' then eqAllF else ⊥
  | _, _ => ⊥

/-- Sources. -/
def srcF : Tag VK AK LK → Tag VK AK LK → Lq.Formula (Fin 2 × Fin 3)
  | .atom a, .var v => if (G.aSrc a).1 = v then selF (G.aSrc a).2 (G.var_ar v) else ⊥
  | _, _ => ⊥

/-- Targets. -/
def tgtF : Tag VK AK LK → Tag VK AK LK → Lq.Formula (Fin 2 × Fin 3)
  | .atom a, .var v => if (G.aTgt a).1 = v then selF (G.aTgt a).2 (G.var_ar v) else ⊥
  | _, _ => ⊥

/-- Letters of occurrences. -/
def labF : Tag VK AK LK → Tag VK AK LK → Lq.Formula (Fin 2 × Fin 3)
  | .occ a b, .letter l =>
    match G.aLet a b with
    | some (l', σ) => if l' = l then selF σ (G.lar l) else ⊥
    | none => ⊥
  | _, _ => ⊥

/-- A unary sort predicate. -/
def sortF (i : Fin 9) (t : Tag VK AK LK) : Lq.Formula (Fin 1 × Fin 3) := boolF (decide (t.sort = i))

/-- The interpretation. -/
noncomputable def interp [Fintype VK] [Fintype AK] [Fintype LK] :
    RelFOInterpretation Lq Language.crpqMin (Tag VK AK LK) 3 where
  relFormula {n} R :=
    match n, R with
    | _, .lt => fun t => ordF (t 0) (t 1)
    | _, .letter => fun t => sortF 0 (t 0)
    | _, .kunit => fun t => sortF 1 (t 0)
    | _, .disj => fun t => sortF 2 (t 0)
    | _, .var => fun t => sortF 3 (t 0)
    | _, .out => fun t => sortF 4 (t 0)
    | _, .atom => fun t => sortF 5 (t 0)
    | _, .fac => fun t => sortF 6 (t 0)
    | _, .occ => fun t => sortF 7 (t 0)
    | _, .digit => fun t => sortF 8 (t 0)
    | _, .plus => fun _ => ⊥
    | _, .one => fun _ => ⊥
    | _, .own => fun t => ownF (t 0) (t 1)
    | _, .ptr => fun _ => ⊥
    | _, .src => fun t => G.srcF (t 0) (t 1)
    | _, .tgt => fun t => G.tgtF (t 0) (t 1)
    | _, .lab => fun t => G.labF (t 0) (t 1)
  domFormula := G.domF

end

end Gadget

end PF
