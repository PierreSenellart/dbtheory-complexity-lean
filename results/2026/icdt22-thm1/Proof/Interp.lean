import Proof.Core
import Proof.Present
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Relativized

/-!
# The first-order interpretation

The output structure has universe the tagged elements `(t, x)` of `Tag × A` allowed by the
domain formula of `t`. Tags are letter tags, automaton families and state tags; the
coordinate `x` is the variable of a letter, the clause or element an automaton is about,
or the coordinate of a state.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Thm1

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The source vocabulary, with the linear order. -/
abbrev L0 : Language := Language.transSys.sum Language.order

/-- The tags of the interpretation. -/
abbrev Tag := LTag ⊕ Fam ⊕ St

/-! ### Formula builders -/

section Builders

variable {α : Type}

/-- `x ≤ y`. -/
def leF (x y : α) : L0.Formula α := Relations.formula₂ leSymb (Term.var x) (Term.var y)

/-- `x = y`. -/
def eqF (x y : α) : L0.Formula α := Term.equal (Term.var x) (Term.var y)

/-- A unary symbol of the transition system, in the ordered expansion. -/
abbrev s1 (R : Language.transSys.Relations 1) : L0.Relations 1 := Sum.inl R

/-- A binary symbol of the transition system, in the ordered expansion. -/
abbrev s2 (R : Language.transSys.Relations 2) : L0.Relations 2 := Sum.inl R

/-- A unary relation of the transition system. -/
def r1F (R : Language.transSys.Relations 1) (x : α) : L0.Formula α :=
  Relations.formula₁ (s1 R) (Term.var x)

/-- A binary relation of the transition system. -/
def r2F (R : Language.transSys.Relations 2) (x y : α) : L0.Formula α :=
  Relations.formula₂ (s2 R) (Term.var x) (Term.var y)

/-- `x` is the least element. -/
noncomputable def isMinF (x : α) : L0.Formula α := fo%[x] ∀ y, leF⟨x, y⟩

/-- `x` is the greatest element. -/
noncomputable def isMaxF (x : α) : L0.Formula α := fo%[x] ∀ y, leF⟨y, x⟩

/-- `x < y`. -/
def ltF (x y : α) : L0.Formula α := leF x y ⊓ ∼(eqF x y)

/-- `y` is the successor of `x`. -/
noncomputable def succF (x y : α) : L0.Formula α :=
  fo%[x, y] ltF⟨x, y⟩ ∧ ∀ z, ltF⟨x, z⟩ → leF⟨y, z⟩

/-- A literal: the formula or its negation. -/
def litF (b : Bool) (φ : L0.Formula α) : L0.Formula α := if b then φ else ∼φ

/-- The conditions `c` hold of the coordinates `s` (state) and `a` (letter). -/
noncomputable def cdF (c : Cd) (s a : α) : L0.Formula α :=
  litF c.aMin (isMinF a) ⊓ litF c.aMax (isMaxF a) ⊓ litF c.sMax (isMaxF s) ⊓
    litF c.succ (succF s a) ⊓ litF c.eq (eqF a s) ⊓ litF c.pos (r2F tsPosIn s a) ⊓
    litF c.neg (r2F tsNegIn s a) ⊓ litF c.sv (r1F tsStateVar a) ⊓ litF c.nxt (r2F tsNext a s)

end Builders

section Realize

variable {A : Type} [Language.transSys.Structure A] [LinearOrder A] {α : Type} {V : α → A}

@[simp] theorem realize_leF {x y : α} : (leF x y).Realize V ↔ V x ≤ V y := by
  simp [leF, Formula.realize_rel₂]

@[simp] theorem realize_eqF {x y : α} : (eqF x y).Realize V ↔ V x = V y := by
  simp [eqF]

@[simp] theorem realize_r1F {R : Language.transSys.Relations 1} {x : α} :
    (r1F R x).Realize V ↔ RelMap R ![V x] := by
  rw [r1F, Formula.realize_rel₁]
  exact Iff.rfl

@[simp] theorem realize_r2F {R : Language.transSys.Relations 2} {x y : α} :
    (r2F R x y).Realize V ↔ RelMap R ![V x, V y] := by
  rw [r2F, Formula.realize_rel₂]
  exact Iff.rfl

@[simp] theorem realize_ltF {x y : α} : (ltF x y).Realize V ↔ V x < V y := by
  simp [ltF, lt_iff_le_and_ne]

@[simp] theorem realize_isMinF {x : α} : (isMinF x).Realize V ↔ IsMinA (V x) := by
  simp only [isMinF, Formula.realize_iAlls, realize_leF, Sum.elim_inl, Sum.elim_inr, IsMinA]
  exact ⟨fun h y => h fun _ => y, fun h i => h _⟩

@[simp] theorem realize_isMaxF {x : α} : (isMaxF x).Realize V ↔ IsMaxA (V x) := by
  simp only [isMaxF, Formula.realize_iAlls, realize_leF, Sum.elim_inl, Sum.elim_inr, IsMaxA]
  exact ⟨fun h y => h fun _ => y, fun h i => h _⟩

@[simp] theorem realize_succF {x y : α} : (succF x y).Realize V ↔ SuccA (V x) (V y) := by
  simp only [succF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp, realize_ltF,
    realize_leF, Sum.elim_inl, Sum.elim_inr, SuccA]
  exact and_congr Iff.rfl ⟨fun h z => h fun _ => z, fun h i => h _⟩

theorem realize_litF {b : Bool} {φ : L0.Formula α} : (litF b φ).Realize V ↔ (b = true ↔ φ.Realize V) := by
  cases b <;> simp [litF]

theorem bool_eq_decide {b : Bool} {P : Prop} [Decidable P] : (b = true ↔ P) ↔ b = decide P := by
  cases b <;> by_cases P <;> simp_all

theorem realize_cdF {c : Cd} {s a : α} : (cdF c s a).Realize V ↔ c = cd (V s) (V a) := by
  classical
  simp only [cdF, Formula.realize_inf, realize_litF, realize_isMinF, realize_isMaxF,
    realize_succF, realize_eqF, realize_r1F, realize_r2F]
  simp only [bool_eq_decide, Cd.ext_iff, cd]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try assumption) <;> (convert ‹_› using 2)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> (try assumption) <;>
      (convert ‹_› using 2)

end Realize

/-! ### Domains -/

/-- The kinds of domain formulas. -/
inductive DomK
  | all
  | min
  | grp (g : Fin 3)

/-- The domain of a state tag. -/
def St.dom : St → DomK
  | .q0 | .q1 | .q2 | .f0 | .fI => .min
  | .fK _ | .fErr | .fFin => .all
  | .c0 g | .cN g | .cY g | .cAcc g | .cFin g => .grp g
  | .l0 _ | .lM _ _ _ | .lAcc _ | .lFin _ => .all

/-- The domain of an automaton family. -/
def Fam.dom : Fam → DomK
  | .Q | .F => .min
  | .C g => .grp g
  | .L _ => .all

/-- The domain of a letter tag. -/
def LTag.dom : LTag → DomK
  | .start | .stop => .min
  | .sym _ _ => .all

/-- The domain of a tag. -/
def tagDom : Tag → DomK
  | .inl ℓ => ℓ.dom
  | .inr (.inl f) => f.dom
  | .inr (.inr σ) => σ.dom

/-- The domain formulas. -/
noncomputable def domF : DomK → L0.Formula (Fin 1)
  | .all => ⊤
  | .min => isMinF 0
  | .grp g => r1F (grp g) 0

/-- The domains, semantically. -/
def DomP {A : Type} [Language.transSys.Structure A] [LinearOrder A] : DomK → A → Prop
  | .all => fun _ => True
  | .min => IsMinA
  | .grp g => fun x => RelMap (grp g) ![x]

/-- The families whose states carry the coordinate of their automaton. -/
def Fam.ownerSame : Fam → Bool
  | .C _ | .L _ => true
  | _ => false

/-! ### The defining formulas -/

/-- The target of a transition. -/
def tgtF : Option (St × Sel) → St → L0.Formula (Fin 3 × Fin 1)
  | some (σ'', .same), σ' => if σ'' = σ' then eqF (2, 0) (0, 0) else ⊥
  | some (σ'', .letter), σ' => if σ'' = σ' then eqF (2, 0) (1, 0) else ⊥
  | none, _ => ⊥

/-- The transitions from a state tag, by a letter tag, to a state tag. -/
noncomputable def transF (σ : St) (ℓ : LTag) (σ' : St) : L0.Formula (Fin 3 × Fin 1) :=
  BoundedFormula.iSup fun c : Cd => cdF c (0, 0) (1, 0) ⊓ tgtF (δ σ ℓ c) σ'

/-- The defining formula of each relation, by the tags of the arguments. -/
noncomputable def relF : ∀ {n : ℕ}, Language.rpqViews.Relations n → (Fin n → Tag) →
    L0.Formula (Fin n × Fin 1)
  | _, .sym, t => match t 0 with
    | .inl _ => ⊤
    | _ => ⊥
  | _, .view, t => match t 0 with
    | .inr (.inl f) => if f = .Q then ⊥ else ⊤
    | _ => ⊥
  | _, .query, t => match t 0 with
    | .inr (.inl f) => if f = .Q then ⊤ else ⊥
    | _ => ⊥
  | _, .stateOf, t => match t 0, t 1 with
    | .inr (.inr σ), .inr (.inl f) =>
        if σ.fam = f then (if f.ownerSame then eqF (1, 0) (0, 0) else ⊤) else ⊥
    | _, _ => ⊥
  | _, .trans, t => match t 0, t 1, t 2 with
    | .inr (.inr σ), .inl ℓ, .inr (.inr σ') => transF σ ℓ σ'
    | _, _, _ => ⊥
  | _, .init, t => match t 0 with
    | .inr (.inr σ) => if σ = σ.fam.init then ⊤ else ⊥
    | _ => ⊥
  | _, .final, t => match t 0 with
    | .inr (.inr σ) => if σ.final then ⊤ else ⊥
    | _ => ⊥

/-- **The interpretation of the reduction.** -/
noncomputable def interp : RelFOInterpretation L0 Language.rpqViews Tag 1 where
  relFormula := relF
  domFormula t := domF (tagDom t)

end Thm1
