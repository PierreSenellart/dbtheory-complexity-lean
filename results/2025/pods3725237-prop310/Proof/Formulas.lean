import Proof.Defs
import DescriptiveComplexity.OrderedComposition
import DescriptiveComplexity.Syntax

/-!
# First-order formulas over the ordered tiling vocabulary

The atoms of the reduction and the conditions of the rules, as formulas over
`Language.wtile.sum Language.order`, with their meaning.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

/-- The input vocabulary, with the order. -/
abbrev WL : FirstOrder.Language.{0, 0} := Language.wtile.sum Language.order

section Atoms

abbrev wtLeS : WL.Relations 2 := Sum.inl wtLe
abbrev wtDigS : WL.Relations 1 := Sum.inl wtDig
abbrev wtTileS : WL.Relations 1 := Sum.inl wtTile
abbrev wtAccS : WL.Relations 1 := Sum.inl wtAcc
abbrev wtBaseS : WL.Relations 1 := Sum.inl wtBase
abbrev wtStartS : WL.Relations 1 := Sum.inl wtStart
abbrev wtEdgeLS : WL.Relations 1 := Sum.inl wtEdgeL
abbrev wtEdgeRS : WL.Relations 1 := Sum.inl wtEdgeR
abbrev wtHorizS : WL.Relations 2 := Sum.inl wtHoriz
abbrev wtVertS : WL.Relations 2 := Sum.inl wtVert
abbrev wtFirstS : WL.Relations 2 := Sum.inl wtFirst
abbrev leS : WL.Relations 2 := Sum.inr leSymb


variable {α : Type}

noncomputable def eqF (x y : α) : WL.Formula α := oEqF x y
noncomputable def leF (x y : α) : WL.Formula α := oLeF x y
noncomputable def ltF (x y : α) : WL.Formula α := oLtF x y
noncomputable def boolF (b : Bool) : WL.Formula α := if b then ⊤ else ⊥
noncomputable def propF (b : Prop) [Decidable b] : WL.Formula α := if b then ⊤ else ⊥
noncomputable def wleF (x y : α) : WL.Formula α :=
  Relations.formula₂ wtLeS (Term.var x) (Term.var y)
noncomputable def digF (x : α) : WL.Formula α := Relations.formula₁ wtDigS (Term.var x)
noncomputable def tileF (x : α) : WL.Formula α := Relations.formula₁ wtTileS (Term.var x)
noncomputable def accF (x : α) : WL.Formula α := Relations.formula₁ wtAccS (Term.var x)
noncomputable def baseF (x : α) : WL.Formula α := Relations.formula₁ wtBaseS (Term.var x)
noncomputable def startF (x : α) : WL.Formula α :=
  Relations.formula₁ wtStartS (Term.var x)
noncomputable def edgeLF (x : α) : WL.Formula α :=
  Relations.formula₁ wtEdgeLS (Term.var x)
noncomputable def edgeRF (x : α) : WL.Formula α :=
  Relations.formula₁ wtEdgeRS (Term.var x)
noncomputable def horizF (x y : α) : WL.Formula α :=
  Relations.formula₂ wtHorizS (Term.var x) (Term.var y)
noncomputable def vertF (x y : α) : WL.Formula α :=
  Relations.formula₂ wtVertS (Term.var x) (Term.var y)
noncomputable def firstF (x y : α) : WL.Formula α :=
  Relations.formula₂ wtFirstS (Term.var x) (Term.var y)

/-- `x` is the least element. -/
noncomputable def isMinF (x : α) : WL.Formula α :=
  BoundedFormula.all (Relations.boundedFormula₂ leS (Term.var (Sum.inl x))
    (Term.var (Sum.inr 0)))

/-- `x` is the greatest element. -/
noncomputable def isMaxF (x : α) : WL.Formula α :=
  BoundedFormula.all (Relations.boundedFormula₂ leS (Term.var (Sum.inr 0))
    (Term.var (Sum.inl x)))

/-- `x` has a bottom-row tile. -/
noncomputable def hasFirstF (x : α) : WL.Formula α :=
  BoundedFormula.ex (Relations.boundedFormula₂ wtFirstS (Term.var (Sum.inl x))
    (Term.var (Sum.inr 0)))

/-- `y` is the successor of `x` in the ambient order. -/
noncomputable def nextF (x y : α) : WL.Formula α :=
  ltF x y ⊓ BoundedFormula.all (∼((Relations.boundedFormula₂ leS
      (Term.var (Sum.inl x)) (Term.var (Sum.inr 0)) ⊓
      ∼(Term.bdEqual (Term.var (Sum.inl x)) (Term.var (Sum.inr 0)))) ⊓
    (Relations.boundedFormula₂ leS (Term.var (Sum.inr 0)) (Term.var (Sum.inl y)) ⊓
      ∼(Term.bdEqual (Term.var (Sum.inr 0)) (Term.var (Sum.inl y))))))

/-- The strict order of the instance. -/
noncomputable def prF (x y : α) : WL.Formula α := wleF x y ⊓ ∼(wleF y x)

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_eqF {x y : α} : (eqF x y).Realize v ↔ v x = v y := by simp [eqF, oEqF]
@[simp] theorem realize_leF {x y : α} : (leF x y).Realize v ↔ v x ≤ v y := by
  simp [leF, oLeF, Formula.realize_rel₂]
@[simp] theorem realize_ltF {x y : α} : (ltF x y).Realize v ↔ v x < v y := by
  simp [ltF, oLtF, oLeF, oEqF, Formula.realize_rel₂, lt_iff_le_and_ne]
@[simp] theorem realize_boolF {b : Bool} : (boolF b).Realize v ↔ b = true := by
  cases b <;> simp [boolF]
@[simp] theorem realize_propF {b : Prop} [Decidable b] : (propF b).Realize v ↔ b := by
  by_cases h : b <;> simp [propF, h]
@[simp] theorem realize_wleF {x y : α} : (wleF x y).Realize v ↔ WTLe (v x) (v y) := by
  simp only [wleF, Formula.realize_rel₂]; rfl
@[simp] theorem realize_digF {x : α} : (digF x).Realize v ↔ WTDig (v x) := by
  simp only [digF, Formula.realize_rel₁]; rfl
@[simp] theorem realize_tileF {x : α} : (tileF x).Realize v ↔ WTTile (v x) := by
  simp only [tileF, Formula.realize_rel₁]; rfl
@[simp] theorem realize_accF {x : α} : (accF x).Realize v ↔ WTAcc (v x) := by
  simp only [accF, Formula.realize_rel₁]; rfl
@[simp] theorem realize_baseF {x : α} : (baseF x).Realize v ↔ WTBase (v x) := by
  simp only [baseF, Formula.realize_rel₁]; rfl
@[simp] theorem realize_startF {x : α} : (startF x).Realize v ↔ WTStart (v x) := by
  simp only [startF, Formula.realize_rel₁]; rfl
@[simp] theorem realize_edgeLF {x : α} : (edgeLF x).Realize v ↔ WTEdgeL (v x) := by
  simp only [edgeLF, Formula.realize_rel₁]; rfl
@[simp] theorem realize_edgeRF {x : α} : (edgeRF x).Realize v ↔ WTEdgeR (v x) := by
  simp only [edgeRF, Formula.realize_rel₁]; rfl
@[simp] theorem realize_horizF {x y : α} : (horizF x y).Realize v ↔ WTHoriz (v x) (v y) := by
  simp only [horizF, Formula.realize_rel₂]; rfl
@[simp] theorem realize_vertF {x y : α} : (vertF x y).Realize v ↔ WTVert (v x) (v y) := by
  simp only [vertF, Formula.realize_rel₂]; rfl
@[simp] theorem realize_firstF {x y : α} : (firstF x y).Realize v ↔ WTFirst (v x) (v y) := by
  simp only [firstF, Formula.realize_rel₂]; rfl
@[simp] theorem realize_prF {x y : α} : (prF x y).Realize v ↔ Pr (v x) (v y) := by
  simp [prF, Pr]

theorem realize_isMinF [Fintype A] [Nonempty A] {x : α} :
    (isMinF x).Realize v ↔ v x = amin A := by
  simp only [isMinF, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    exact le_antisymm (h (amin A)) (Finset.min'_le _ _ (Finset.mem_univ _))
  · intro h y
    rw [h]
    exact Finset.min'_le _ _ (Finset.mem_univ _)

theorem realize_isMaxF [Fintype A] [Nonempty A] {x : α} :
    (isMaxF x).Realize v ↔ v x = amax A := by
  simp only [isMaxF, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    exact le_antisymm (Finset.le_max' _ _ (Finset.mem_univ _)) (h (amax A))
  · intro h y
    rw [h]
    exact Finset.le_max' _ _ (Finset.mem_univ _)

theorem realize_hasFirstF {x : α} : (hasFirstF x).Realize v ↔ WTHasFirst (v x) := by
  simp only [hasFirstF, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem realize_nextF {x y : α} : (nextF x y).Realize v ↔ ANext (v x) (v y) := by
  simp only [nextF, Formula.realize_inf, realize_ltF, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_not, BoundedFormula.realize_inf, BoundedFormula.realize_rel₂,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl, Sum.elim_inr, ANext]
  rw [← Formula.Realize, realize_ltF]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun z ⟨hz1, hz2⟩ => h2 z ⟨⟨hz1.le, hz1.ne⟩, ⟨hz2.le, hz2.ne⟩⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun z ⟨⟨hz1, hz1'⟩, ⟨hz2, hz2'⟩⟩ => h2 z ⟨lt_of_le_of_ne hz1 hz1',
      lt_of_le_of_ne hz2 hz2'⟩⟩

end Atoms

end Proof

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

section Rules

/-- The carry update. -/
noncomputable def updFm (f : Bool) (a y : Fin 4) (bb : Bool) : WL.Formula (Fin 4) :=
  boolF f ⊓ ((digF y ⊓ prF a y).imp (boolF bb))

/-- Branch B of E9: `m` is the greatest element. -/
noncomputable def okBFm (m y : Fin 4) (bb : Bool) : WL.Formula (Fin 4) :=
  ((eqF y m).imp (boolF bb)) ⊓ ((prF m y).imp (∼(boolF bb)))

/-- Branch B of E9: a violation. -/
noncomputable def violFm (m y : Fin 4) (bb : Bool) : WL.Formula (Fin 4) :=
  wleF y m ⊓ ((boolF bb).iff (∼(hasFirstF y)))

/-- **The conditions of the rules, as formulas** in the coordinates `j, p, ℓ, r`. -/
noncomputable def ruleF : Rule → WL.Formula (Fin 4)
  | .kh1 => ⊤
  | .kbeg => isMinF 3
  | .kbit b => eqF 2 1 ⊓ (nextF 1 3 ⊓ (boolF b).imp (digF 2))
  | .kbitL b => eqF 2 1 ⊓ (isMaxF 1 ⊓ (boolF b).imp (digF 2))
  | .ktile => tileF 2 ⊓ isMinF 3
  | .ktileE => tileF 2
  | .ksep => isMinF 3
  | .kfin => ⊤
  | .kh2 => ⊤
  | .e1beg => ⊤
  | .e1sep => ⊤
  | .e1loop _ => ⊤
  | .e1hit => ⊤
  | .e2start => digF 2
  | .e2loop _ => ⊤
  | .e2tile => ⊤
  | .e2sep => ⊤
  | .e2fin => ⊤
  | .e3start b => isMinF 2 ⊓ (boolF b).iff (digF 2)
  | .e3loop b => (boolF b).iff (digF 2)
  | .e3tile => ⊤
  | .e3next _ => ⊤
  | .e4sPre bb f' => isMinF 2 ⊓ (∼(eqF 2 3) ⊓ (digF 3 ⊓ (boolF f').iff (updFm true 3 2 bb)))
  | .e4sPost _ => isMinF 2 ⊓ (eqF 2 3 ⊓ digF 3)
  | .e4pre f bb f' => eqF 3 1 ⊓ (∼(eqF 2 1) ⊓ (boolF f').iff (updFm f 1 2 bb))
  | .e4toPost _ _ => eqF 3 1 ⊓ eqF 2 1
  | .e4post _ f bb f' => eqF 3 1 ⊓ (boolF f').iff (updFm f 1 2 bb)
  | .e4tile _ _ => eqF 3 1
  | .e4nxt _ _ => eqF 3 1 ⊓ ∼(eqF 2 1)
  | .e4hit _ => eqF 2 1
  | .e5start => eqF 3 2
  | .e5loop _ => eqF 3 1
  | .e5hit => ∼(horizF 1 2)
  | .e6beg => ⊤
  | .e6sep => ⊤
  | .e6loop _ => ⊤
  | .e6hit => ∼(edgeLF 2)
  | .e7start => ∼(edgeRF 2)
  | .e7sep => ⊤
  | .e7fin => ⊤
  | .e8beg => ⊤
  | .e8loop _ => ⊤
  | .e8hit => ∼(startF 2)
  | .e9beg => ⊤
  | .e9loopB _ => ⊤
  | .e9loopT => ⊤
  | .e9aStart bb => isMinF 2 ⊓ (hasFirstF 3 ⊓ (boolF bb).iff (wleF 2 3 ⊓ hasFirstF 2))
  | .e9aLoop bb => eqF 3 1 ⊓ (boolF bb).iff (wleF 2 1 ⊓ hasFirstF 2)
  | .e9aHit => ∼(firstF 1 2)
  | .e9bStart bb f' => isMinF 2 ⊓ (okBFm 3 2 bb ⊓ (boolF f').iff (violFm 3 2 bb))
  | .e9bLoop f bb f' => eqF 3 1 ⊓ (okBFm 1 2 bb ⊓ (boolF f').iff (boolF f ⊔ violFm 1 2 bb))
  | .e9bHit => ∼(baseF 2)
  | .e10beg => ⊤
  | .e10sep => ⊤
  | .e10loopB _ => ⊤
  | .e10loopT => ∼(accF 2)
  | .e10fin => ⊤
  | .gsStart _ => isMinF 2
  | .gs1loop _ => ⊤
  | .gs1tile => eqF 3 2
  | .gs2loopB _ => eqF 3 1
  | .gs2loopT => eqF 3 1
  | .gs2sep => eqF 3 1
  | .gs3loopB _ => eqF 3 1
  | .gs3loopT => eqF 3 1
  | .gsHit => ∼(vertF 1 2)
  | .ga0loop _ => ⊤
  | .ga0hit _ => eqF 2 0
  | .ga1loop _ _ => ⊤
  | .ga1tile _ => ⊤
  | .ga2loopB _ _ => ⊤
  | .ga2loopT _ => ⊤
  | .ga2sep _ => ⊤
  | .ga3loopB _ _ => ⊤
  | .ga3loopT _ => ⊤
  | .ga3hit _ => eqF 2 0
  | .ga4loop _ => ⊤
  | .ga4tile => ⊤
  | .atS => ⊤
  | .atD => eqF 2 0

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem realize_updFm {f bb : Bool} {a y : Fin 4} {v : Fin 4 → A} :
    (updFm f a y bb).Realize v ↔ Upd f (v a) (v y) bb := by
  simp [updFm, Upd, Dg]

theorem realize_okBFm {m y : Fin 4} {bb : Bool} {v : Fin 4 → A} :
    (okBFm m y bb).Realize v ↔ OkB (v m) (v y) bb := by
  simp [okBFm, OkB]

theorem realize_violFm {m y : Fin 4} {bb : Bool} {v : Fin 4 → A} :
    (violFm m y bb).Realize v ↔ Viol (v m) (v y) bb := by
  simp [violFm, Viol, realize_hasFirstF]

/-- **The formulas of the rules mean their conditions.** -/
theorem realize_ruleF (n : Rule) (v : Fin 4 → A) :
    (ruleF n).Realize v ↔ n.sem (v 0) (v 1) (v 2) (v 3) := by
  cases n <;> simp [ruleF, Rule.sem, realize_isMinF, realize_isMaxF, realize_nextF,
    realize_hasFirstF, realize_updFm, realize_okBFm, realize_violFm, Dg, eq_comm]

end Rules

end Proof
