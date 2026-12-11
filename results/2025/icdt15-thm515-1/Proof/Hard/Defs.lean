import Proof.Boolean
import DescriptiveComplexity.Problems.Qbf

/-!
# The reduction from `QBF 2`: tags and formulas

The output instance of `∃ν₀ ∀ν₁ ⋁_c ⋀_{ℓ ∈ c} ℓ` is a Boolean annotated CQ. Writing
`Ψ = ⋀_c ⋁_{ℓ ∈ c} ¬ℓ` for the negation of the matrix, the QBF holds iff some `ν₀` makes `Ψ`
unsatisfiable in `ν₁`. The instance has

* relation symbols `Cl_c` (unary) for each clause `c`, `Occ_{c,x}` (binary) for each occurrence
  of a variable `x` in `c`, and `T_x`, `F_x` (unary) for each element `x`;
* one positive example `P`: values `w_c`, `z⁰_x`, `z¹_x`, facts `Cl_c(w_c)`,
  `Occ_{c,x}(w_c, zᵇ_x)` (both `b`), `T_x(z¹_x)` and `F_x(z⁰_x)`;
* a negative example `N` checking satisfiability of `Ψ`: values `0`, `1` and a selector
  `s_{c,x}` per occurrence, with `Cl_c(s_{c,x})`, `Occ_{c,u}(s_{c,x}, b)` when `u ≠ x` or `b`
  makes the literal of `x` in `c` true, and the labels `T_x(b)`, `F_x(b)` for the values `b`
  allowed by the blocks of `x` when `ν₀(x)` is true, resp. false;
* one negative "escape" example per class of symbols (`{Cl_c}`, `{Occ_{c,x}}`, `{T_x, F_x}`):
  a single element carrying every fact over every symbol outside the class;
* the bound `d`, the number of classes.
-/

set_option linter.unusedSimpArgs false

namespace EDF.Hard
open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The source vocabulary. -/
abbrev QL : Language := Language.qbf 2
/-- The ordered source vocabulary. -/
abbrev QO : Language := QL.sum Language.order

/-- Kinds of index elements (relation symbols and positions). -/
inductive IK | pos0 | pos1 | cl | occ | lab (b : Bool)
  deriving DecidableEq, Fintype
/-- Kinds of example elements. -/
inductive EK | q | p | n | cl | occ | lab
  deriving DecidableEq
instance : Fintype EK := ⟨{.q, .p, .n, .cl, .occ, .lab}, by intro x; cases x <;> simp⟩
/-- Kinds of value elements. -/
inductive VK | w | z (b : Bool) | nb (b : Bool) | s
  deriving DecidableEq, Fintype
/-- Kinds of classes of relation symbols. -/
inductive SK | cl | occ | lab
  deriving DecidableEq
instance : Fintype SK := ⟨{.cl, .occ, .lab}, by intro x; cases x <;> simp⟩
/-- Kinds of fact elements. -/
inductive FK | pcl | pocc (b : Bool) | plab (b : Bool) | ncl | nocc (b : Bool)
  | nlab (t b : Bool) | e (σ : SK) (r : IK)
  deriving DecidableEq, Fintype
/-- Tags of the output elements. -/
inductive Tag | idx (k : IK) | ex (k : EK) | val (k : VK) | fact (k : FK)
  deriving DecidableEq, Fintype

instance : Nonempty Tag := ⟨.idx .pos0⟩

/-! ### Formula builders -/

abbrev clSym : QO.Relations 1 := Sum.inl qbfIsClause
abbrev posSym : QO.Relations 2 := Sum.inl qbfPosIn
abbrev negSym : QO.Relations 2 := Sum.inl qbfNegIn
abbrev blkSym (i : Fin 2) : QO.Relations 1 := Sum.inl (qbfBlock i)

section Builders
variable {α : Type}

def eqF (a b : α) : QO.Formula α := Term.equal (Term.var a) (Term.var b)
def leF (a b : α) : QO.Formula α := Relations.formula₂ leSymb (Term.var a) (Term.var b)
def ltF (a b : α) : QO.Formula α := leF a b ⊓ ∼(leF b a)
def clF (a : α) : QO.Formula α := Relations.formula₁ clSym (Term.var a)
def posF (a b : α) : QO.Formula α :=
  Relations.formula₂ posSym (Term.var a) (Term.var b)
def negF (a b : α) : QO.Formula α :=
  Relations.formula₂ negSym (Term.var a) (Term.var b)
def blkF (i : Fin 2) (a : α) : QO.Formula α :=
  Relations.formula₁ (blkSym i) (Term.var a)
noncomputable def botF (a : α) : QO.Formula α :=
  Formula.iAlls (Fin 1) (leF (Sum.inl a) (Sum.inr 0))
def condF (c : Prop) [Decidable c] (φ : QO.Formula α) : QO.Formula α := if c then φ else ⊥
def occF (c x : α) : QO.Formula α := clF c ⊓ (posF c x ⊔ negF c x)
def satF (b : Bool) (c x : α) : QO.Formula α := if b then negF c x else posF c x
def allowedF (t b : Bool) (x : α) : QO.Formula α :=
  match t, b with
  | true, true => blkF 0 x ⊔ blkF 1 x
  | true, false => ∼(blkF 0 x)
  | false, true => blkF 1 x
  | false, false => ⊤

end Builders

/-! ### The source predicates -/

section Preds
variable {A : Type} [QL.Structure A]

def IsCl (c : A) : Prop := RelMap (qbfIsClause (k := 2)) ![c]
def PosIn (c x : A) : Prop := RelMap (qbfPosIn (k := 2)) ![c, x]
def NegIn (c x : A) : Prop := RelMap (qbfNegIn (k := 2)) ![c, x]
def Blk (i : Fin 2) (x : A) : Prop := RelMap (qbfBlock i) ![x]
/-- `x` occurs in the clause `c`. -/
def Occ (c x : A) : Prop := IsCl c ∧ (PosIn c x ∨ NegIn c x)
/-- The truth value `b` of `x` makes a literal of `x` in `c` false (a literal of `Ψ` true). -/
def SatV (b : Bool) (c x : A) : Prop := if b then NegIn c x else PosIn c x
/-- The truth value `b` of `x` is possible when `ν₀(x) = t`. -/
def Allowed (t b : Bool) (x : A) : Prop :=
  (b = true → (Blk 0 x ∧ t = true) ∨ Blk 1 x) ∧ (b = false → ¬ (Blk 0 x ∧ t = true))

end Preds

section Realize
variable {A : Type} [QL.Structure A] [LinearOrder A] {α : Type} {v : α → A}

@[simp] theorem realize_eqF (a b : α) : (eqF a b).Realize v ↔ v a = v b := by
  simp only [eqF, Formula.realize_equal, Term.realize_var]
@[simp] theorem realize_leF (a b : α) : (leF a b).Realize v ↔ v a ≤ v b := by
  simp only [leF, Formula.realize_rel₂, Term.realize_var, relMap_leSymb]
  rfl
@[simp] theorem realize_ltF (a b : α) : (ltF a b).Realize v ↔ v a < v b := by
  simp only [ltF, Formula.realize_inf, Formula.realize_not, realize_leF, lt_iff_le_not_ge]
@[simp] theorem realize_clF (a : α) : (clF a).Realize v ↔ IsCl (v a) := by
  simp only [clF, Formula.realize_rel₁, Term.realize_var, IsCl]
  exact DescriptiveComplexity.relMap_sumInl _ _
@[simp] theorem realize_posF (a b : α) : (posF a b).Realize v ↔ PosIn (v a) (v b) := by
  simp only [posF, Formula.realize_rel₂, Term.realize_var, PosIn]
  exact DescriptiveComplexity.relMap_sumInl _ _
@[simp] theorem realize_negF (a b : α) : (negF a b).Realize v ↔ NegIn (v a) (v b) := by
  simp only [negF, Formula.realize_rel₂, Term.realize_var, NegIn]
  exact DescriptiveComplexity.relMap_sumInl _ _
@[simp] theorem realize_blkF (i : Fin 2) (a : α) : (blkF i a).Realize v ↔ Blk i (v a) := by
  simp only [blkF, Formula.realize_rel₁, Term.realize_var, Blk]
  exact DescriptiveComplexity.relMap_sumInl _ _
@[simp] theorem realize_botF (a : α) : (botF a).Realize v ↔ ∀ y, v a ≤ y := by
  simp only [botF, Formula.realize_iAlls]
  constructor
  · intro h y
    have := h (fun _ => y)
    simp only [Formula.Realize, leF, BoundedFormula.realize_rel₂, Term.realize_var,
      relMap_leSymb] at this
    exact this
  · intro h i
    simp only [Formula.Realize, leF, BoundedFormula.realize_rel₂, Term.realize_var,
      relMap_leSymb]
    exact h (i 0)
@[simp] theorem realize_condF (c : Prop) [Decidable c] (φ : QO.Formula α) :
    (condF c φ).Realize v ↔ c ∧ φ.Realize v := by
  unfold condF; split_ifs with h <;> simp [h]
@[simp] theorem realize_occF (c x : α) : (occF c x).Realize v ↔ Occ (v c) (v x) := by
  simp [occF, Occ]
@[simp] theorem realize_satF (b : Bool) (c x : α) :
    (satF b c x).Realize v ↔ SatV b (v c) (v x) := by
  cases b <;> simp [satF, SatV]
@[simp] theorem realize_allowedF (t b : Bool) (x : α) :
    (allowedF t b x).Realize v ↔ Allowed t b (v x) := by
  cases t <;> cases b <;> simp [allowedF, Allowed]

end Realize

/-! ### Coordinates and validity of the output elements

Coordinates are `Fin 4 → A`: `0` holds a clause, `1` a variable; for the facts of the escape
examples, `2` and `3` hold the clause and the variable of the relation symbol of the fact; for
the occurrence facts of `N`, `2` holds the variable `u` of the relation symbol `Occ_{c,u}`.
Unused coordinates are the least element. -/

/-- The coordinates used by an index kind, from position `o`. -/
def usedIK (k : IK) (o : ℕ) (j : Fin 4) : Bool :=
  match k with
  | .cl => j.val == o
  | .occ => j.val == o || j.val == o + 1
  | .lab _ => j.val == o + 1
  | _ => false

/-- The coordinates used by a class kind. -/
def usedSK (σ : SK) (j : Fin 4) : Bool :=
  match σ with
  | .cl => j.val == 0
  | .occ => j.val == 0 || j.val == 1
  | .lab => j.val == 1

/-- The coordinates used by each tag. -/
def used : Tag → Fin 4 → Bool
  | .idx k, j => usedIK k 0 j
  | .ex .cl, j => j.val == 0
  | .ex .occ, j => j.val == 0 || j.val == 1
  | .ex .lab, j => j.val == 1
  | .ex _, _ => false
  | .val .w, j => j.val == 0
  | .val (.z _), j => j.val == 1
  | .val (.nb _), _ => false
  | .val .s, j => j.val == 0 || j.val == 1
  | .fact .pcl, j => j.val == 0
  | .fact (.pocc _), j => j.val == 0 || j.val == 1
  | .fact (.plab _), j => j.val == 1
  | .fact .ncl, j => j.val == 0 || j.val == 1
  | .fact (.nocc _), j => j.val == 0 || j.val == 1 || j.val == 2
  | .fact (.nlab _ _), j => j.val == 1
  | .fact (.e σ r), j => usedSK σ j || usedIK r 2 j

/-- The validity of the used coordinates of a class kind. -/
def validSK (σ : SK) : QO.Formula (Fin 4) :=
  match σ with
  | .cl => clF 0
  | .occ => occF 0 1
  | .lab => ⊤

/-- The validity of the used coordinates of a relation symbol, at positions `2`, `3`. -/
def validR (r : IK) : QO.Formula (Fin 4) :=
  match r with
  | .cl => clF 2
  | .occ => occF 2 3
  | .lab _ => ⊤
  | _ => ⊥

/-- The relation symbol at positions `2`, `3` is not in the class at positions `0`, `1`. -/
def notInF (σ : SK) (r : IK) : QO.Formula (Fin 4) :=
  match σ, r with
  | .cl, .cl => ∼(eqF 0 2)
  | .occ, .occ => ∼(eqF 0 2 ⊓ eqF 1 3)
  | .lab, .lab _ => ∼(eqF 1 3)
  | _, _ => ⊤

/-- The validity of the used coordinates of each tag. -/
def validF : Tag → QO.Formula (Fin 4)
  | .idx .cl => clF 0
  | .idx .occ => occF 0 1
  | .ex .cl => clF 0
  | .ex .occ => occF 0 1
  | .val .w => clF 0
  | .val .s => occF 0 1
  | .fact .pcl => clF 0
  | .fact (.pocc _) => occF 0 1
  | .fact .ncl => occF 0 1
  | .fact (.nocc b) => occF 0 1 ⊓ (occF 0 2 ⊓ (∼(eqF 1 2) ⊔ satF b 0 1))
  | .fact (.nlab t b) => allowedF t b 1
  | .fact (.e σ r) => validSK σ ⊓ (validR r ⊓ notInF σ r)
  | _ => ⊤

/-- An unused coordinate is the least element. -/
noncomputable def minIf (t : Tag) (j : Fin 4) : QO.Formula (Fin 4) :=
  if used t j then ⊤ else botF j

/-- The domain formula of a tag. -/
noncomputable def domF (t : Tag) : QO.Formula (Fin 4) :=
  validF t ⊓ (minIf t 0 ⊓ (minIf t 1 ⊓ (minIf t 2 ⊓ minIf t 3)))

/-! ### The relations -/

/-- The rank of an index kind in the order of index elements. -/
def rkI : IK → ℕ
  | .pos0 => 0
  | .pos1 => 1
  | .cl => 2
  | .occ => 3
  | .lab false => 4
  | .lab true => 5

/-- The example of a fact kind. -/
def exOf : FK → EK
  | .pcl | .pocc _ | .plab _ => .p
  | .ncl | .nocc _ | .nlab _ _ => .n
  | .e .cl _ => .cl
  | .e .occ _ => .occ
  | .e .lab _ => .lab

/-- The escape example of a class kind. -/
def ekOf : SK → EK
  | .cl => .cl
  | .occ => .occ
  | .lab => .lab

/-- The kind of the relation symbol of a fact kind. -/
def symKind : FK → IK
  | .pcl | .ncl => .cl
  | .pocc _ | .nocc _ => .occ
  | .plab b => .lab b
  | .nlab t _ => .lab t
  | .e _ r => r

/-- The coordinates of a fact giving the coordinates `0`, `1` of its relation symbol. -/
def sc0 : FK → Fin 4
  | .e _ _ => 2
  | _ => 0
def sc1 : FK → Fin 4
  | .ncl | .nocc _ => 2
  | .e _ _ => 3
  | _ => 1

/-- Argument `0` (free variables `(0, j)`), `1` and `2`. -/
abbrev c3 (i : Fin 3) (j : Fin 4) : Fin 3 × Fin 4 := (i, j)

/-- The defining formula of `arg a n w`, for a fact kind `k` and the tags of `n` and `w`. -/
def argF (k : FK) (kn : IK) (tw : Tag) : QO.Formula (Fin 3 × Fin 4) :=
  match k with
  | .pcl => condF (kn = .pos0 ∧ tw = .val .w) (eqF (c3 2 0) (c3 0 0))
  | .pocc b => condF (kn = .pos0 ∧ tw = .val .w) (eqF (c3 2 0) (c3 0 0)) ⊔
      condF (kn = .pos1 ∧ tw = .val (.z b)) (eqF (c3 2 1) (c3 0 1))
  | .plab b => condF (kn = .pos0 ∧ tw = .val (.z b)) (eqF (c3 2 1) (c3 0 1))
  | .ncl => condF (kn = .pos0 ∧ tw = .val .s) (eqF (c3 2 0) (c3 0 0) ⊓ eqF (c3 2 1) (c3 0 1))
  | .nocc b => condF (kn = .pos0 ∧ tw = .val .s) (eqF (c3 2 0) (c3 0 0) ⊓ eqF (c3 2 1) (c3 0 1)) ⊔
      condF (kn = .pos1 ∧ tw = .val (.nb b)) ⊤
  | .nlab _ b => condF (kn = .pos0 ∧ tw = .val (.nb b)) ⊤
  | .e σ r => condF ((kn = .pos0 ∨ (kn = .pos1 ∧ r = .occ)) ∧ tw = .ex (ekOf σ))
      (eqF (c3 2 0) (c3 0 0) ⊓ eqF (c3 2 1) (c3 0 1))

/-- Lexicographic comparison of the coordinates of arguments `0` and `1`. -/
noncomputable def lexF : QO.Formula (Fin 2 × Fin 4) :=
  ltF (0, 0) (1, 0) ⊔ (eqF (0, 0) (1, 0) ⊓ (ltF (0, 1) (1, 1) ⊔ (eqF (0, 1) (1, 1) ⊓
    (ltF (0, 2) (1, 2) ⊔ (eqF (0, 2) (1, 2) ⊓ ltF (0, 3) (1, 3))))))

/-- The defining formulas of the relations. -/
noncomputable def relF : ∀ {n : ℕ}, L.Relations n → (Fin n → Tag) → QO.Formula (Fin n × Fin 4)
  | _, .num, t => match t 0 with
    | .idx _ => ⊤
    | _ => ⊥
  | _, .lt, t => match t 0, t 1 with
    | .idx k, .idx k' => if rkI k < rkI k' then ⊤ else if rkI k = rkI k' then lexF else ⊥
    | _, _ => ⊥
  | _, .bnd, t => match t 0 with
    | .idx .cl | .idx .occ | .idx (.lab true) => ⊤
    | _ => ⊥
  | _, .ex, t => match t 0 with
    | .ex _ => ⊤
    | _ => ⊥
  | _, .query, t => match t 0 with
    | .ex .q => ⊤
    | _ => ⊥
  | _, .pos, t => match t 0 with
    | .ex .p => ⊤
    | _ => ⊥
  | _, .factOf, t => match t 0, t 1 with
    | .fact (.e σ r), .ex k => condF (k = exOf (.e σ r)) (eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (1, 1))
    | .fact f, .ex k => condF (k = exOf f) ⊤
    | _, _ => ⊥
  | _, .sym, t => match t 0, t 1 with
    | .fact f, .idx k => condF (k = symKind f) (eqF (1, 0) (0, sc0 f) ⊓ eqF (1, 1) (0, sc1 f))
    | _, _ => ⊥
  | _, .arg, t => match t 0, t 1 with
    | .fact f, .idx k => argF f k (t 2)
    | _, _ => ⊥
  | _, .tup, _ => ⊥
  | _, .bad, _ => ⊥

/-- **The interpretation.** -/
noncomputable def interp : RelFOInterpretation QO L Tag 4 where
  relFormula := relF
  domFormula := domF

end EDF.Hard
