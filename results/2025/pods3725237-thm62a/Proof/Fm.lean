import Proof.Full

/-!
# Formulas over wide tile systems

Builders of first-order formulas over `wtile.sum order` used by the interpretation, each
with its realization as a predicate of the encoding.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Fm

open DescriptiveComplexity FirstOrder Language Structure Enc

/-- The source vocabulary: wide tile systems with a linear order. -/
abbrev LS : Language := Language.wtile.sum Language.order

/-- A unary symbol of the instance. -/
abbrev sym1 (r : Language.wtile.Relations 1) : LS.Relations 1 := Sum.inl r

/-- A binary symbol of the instance. -/
abbrev sym2 (r : Language.wtile.Relations 2) : LS.Relations 2 := Sum.inl r

/-- The ambient order symbol. -/
abbrev ordSym : LS.Relations 2 := Sum.inr leSymb

variable {α : Type}

/-- A unary relation of the instance. -/
def r1 (r : Language.wtile.Relations 1) (x : α) : LS.Formula α :=
  Relations.formula₁ (sym1 r) (Term.var x)

/-- A binary relation of the instance. -/
def r2 (r : Language.wtile.Relations 2) (x y : α) : LS.Formula α :=
  Relations.formula₂ (sym2 r) (Term.var x) (Term.var y)

/-- The ambient order. -/
def le (x y : α) : LS.Formula α :=
  Relations.formula₂ ordSym (Term.var x) (Term.var y)

/-- Equality. -/
def eq (x y : α) : LS.Formula α := Term.equal (Term.var x) (Term.var y)

/-- A Boolean constant. -/
def bc (b : Bool) : LS.Formula α := if b then ⊤ else ⊥

/-- Equivalence. -/
def iff (φ ψ : LS.Formula α) : LS.Formula α := φ.iff ψ

/-- Existential quantification over one more variable. -/
def ex (φ : LS.Formula (Option α)) : LS.Formula α :=
  ∃' (BoundedFormula.relabel (fun o : Option α => match o with
    | none => (Sum.inr 0 : α ⊕ Fin 1)
    | some a => Sum.inl a) φ)

/-- Universal quantification over one more variable. -/
def all (φ : LS.Formula (Option α)) : LS.Formula α :=
  ∀' (BoundedFormula.relabel (fun o : Option α => match o with
    | none => (Sum.inr 0 : α ⊕ Fin 1)
    | some a => Sum.inl a) φ)

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_r1 (r : Language.wtile.Relations 1) (x : α) :
    (r1 r x).Realize v ↔ RelMap r ![v x] := by
  rw [r1, Formula.realize_rel₁]
  simp only [Term.realize_var]
  exact Iff.rfl

@[simp] theorem realize_r2 (r : Language.wtile.Relations 2) (x y : α) :
    (r2 r x y).Realize v ↔ RelMap r ![v x, v y] := by
  rw [r2, Formula.realize_rel₂]
  simp only [Term.realize_var]
  exact Iff.rfl

@[simp] theorem realize_le (x y : α) : (le x y).Realize v ↔ v x ≤ v y := by
  rw [le, Formula.realize_rel₂]
  simp only [Term.realize_var]
  exact Iff.rfl

@[simp] theorem realize_eq (x y : α) : (eq x y).Realize v ↔ v x = v y := by
  simp [eq]

@[simp] theorem realize_bc (b : Bool) : (bc b : LS.Formula α).Realize v ↔ b = true := by
  cases b <;> simp [bc]

@[simp] theorem realize_iff (φ ψ : LS.Formula α) : (iff φ ψ).Realize v ↔ (φ.Realize v ↔ ψ.Realize v) := by
  simp [iff]

@[simp] theorem realize_ex (φ : LS.Formula (Option α)) :
    (ex φ).Realize v ↔ ∃ a : A, φ.Realize fun o => o.elim a v := by
  simp only [ex, Formula.Realize, BoundedFormula.realize_ex]
  refine exists_congr fun a => ?_
  rw [BoundedFormula.realize_relabel]
  refine iff_of_eq (congrArg₂ (fun f xs => BoundedFormula.Realize φ f xs) (funext fun o => ?_)
    (Subsingleton.elim _ _))
  rcases o with _ | b
  · simp [Fin.snoc]
  · simp

@[simp] theorem realize_all (φ : LS.Formula (Option α)) :
    (all φ).Realize v ↔ ∀ a : A, φ.Realize fun o => o.elim a v := by
  simp only [all, Formula.Realize, BoundedFormula.realize_all]
  refine forall_congr' fun a => ?_
  rw [BoundedFormula.realize_relabel]
  refine iff_of_eq (congrArg₂ (fun f xs => BoundedFormula.Realize φ f xs) (funext fun o => ?_)
    (Subsingleton.elim _ _))
  rcases o with _ | b
  · simp [Fin.snoc]
  · simp

/-! ### The predicates of the encoding -/

def dig (x : α) : LS.Formula α := r1 wtDig x
def tile (x : α) : LS.Formula α := r1 wtTile x
def acc (x : α) : LS.Formula α := r1 wtAcc x
def base (x : α) : LS.Formula α := r1 wtBase x
def start (x : α) : LS.Formula α := r1 wtStart x
def edgeL (x : α) : LS.Formula α := r1 wtEdgeL x
def edgeR (x : α) : LS.Formula α := r1 wtEdgeR x
def wle (x y : α) : LS.Formula α := r2 wtLe x y
def horiz (x y : α) : LS.Formula α := r2 wtHoriz x y
def vert (x y : α) : LS.Formula α := r2 wtVert x y
def first (x y : α) : LS.Formula α := r2 wtFirst x y

/-- The instance's strict order. -/
def lt (x y : α) : LS.Formula α := wle x y ⊓ ∼(eq x y)

/-- An element with a bottom-row tile. -/
def hf (x : α) : LS.Formula α := ex (first (some x) none)

/-- `Enc.Static`. -/
def static (m : α) : LS.Formula α :=
  all (∼(dig none) ⟹ ∼(wle none (some m) ⊓ hf none))

/-- `Enc.DMax`. -/
def dmax (d : α) : LS.Formula α := dig d ⊓ all (dig none ⟹ wle none (some d))

/-- `Enc.DMin`. -/
def dmin (d : α) : LS.Formula α := dig d ⊓ all (dig none ⟹ wle (some d) none)

/-- `Enc.DPred`. -/
def dpred (d d' : α) : LS.Formula α :=
  dig d' ⊓ lt d' d ⊓ all (dig none ⟹ lt none (some d) ⟹ wle none (some d'))

/-- `Enc.NoDig`. -/
def noDig : LS.Formula α := all (∼(dig none))

/-- The least element of the ambient order. -/
def isMin (x : α) : LS.Formula α := all (le (some x) none)

/-- The instance's order is linear. -/
def lin : LS.Formula α :=
  all (wle none none) ⊓
  all (all (all (wle (some (some none)) (some none) ⟹ wle (some none) none ⟹
    wle (some (some none)) none))) ⊓
  all (all (wle (some none) none ⟹ wle none (some none) ⟹ eq (some none) none)) ⊓
  all (all (wle (some none) none ⊔ wle none (some none)))

@[simp] theorem realize_dig (x : α) : (dig x).Realize v ↔ WTDig (v x) := realize_r1 _ _
@[simp] theorem realize_tile (x : α) : (tile x).Realize v ↔ WTTile (v x) := realize_r1 _ _
@[simp] theorem realize_acc (x : α) : (acc x).Realize v ↔ WTAcc (v x) := realize_r1 _ _
@[simp] theorem realize_base (x : α) : (base x).Realize v ↔ WTBase (v x) := realize_r1 _ _
@[simp] theorem realize_start (x : α) : (start x).Realize v ↔ WTStart (v x) := realize_r1 _ _
@[simp] theorem realize_edgeL (x : α) : (edgeL x).Realize v ↔ WTEdgeL (v x) := realize_r1 _ _
@[simp] theorem realize_edgeR (x : α) : (edgeR x).Realize v ↔ WTEdgeR (v x) := realize_r1 _ _
@[simp] theorem realize_wle (x y : α) : (wle x y).Realize v ↔ WTLe (v x) (v y) := realize_r2 _ _ _
@[simp] theorem realize_horiz (x y : α) : (horiz x y).Realize v ↔ WTHoriz (v x) (v y) :=
  realize_r2 _ _ _
@[simp] theorem realize_vert (x y : α) : (vert x y).Realize v ↔ WTVert (v x) (v y) :=
  realize_r2 _ _ _
@[simp] theorem realize_first (x y : α) : (first x y).Realize v ↔ WTFirst (v x) (v y) :=
  realize_r2 _ _ _

@[simp] theorem realize_lt (x y : α) : (lt x y).Realize v ↔ Wd.Lt (v x) (v y) := by
  simp [lt, Wd.Lt]

@[simp] theorem realize_hf (x : α) : (hf x).Realize v ↔ WTHasFirst (v x) := by
  simp [hf, WTHasFirst]

@[simp] theorem realize_static (m : α) : (static m).Realize v ↔ Static (v m) := by
  simp [static, Static]

@[simp] theorem realize_dmax (d : α) : (dmax d).Realize v ↔ DMax (v d) := by
  simp [dmax, DMax]

@[simp] theorem realize_dmin (d : α) : (dmin d).Realize v ↔ DMin (v d) := by
  simp [dmin, DMin]

@[simp] theorem realize_dpred (d d' : α) : (dpred d d').Realize v ↔ DPred (v d) (v d') := by
  simp [dpred, DPred, and_assoc]

@[simp] theorem realize_noDig : (noDig : LS.Formula α).Realize v ↔ NoDig (A := A) := by
  simp [noDig, NoDig]

@[simp] theorem realize_isMin (x : α) : (isMin x).Realize v ↔ ∀ z, v x ≤ z := by
  simp [isMin]

@[simp] theorem realize_lin : (lin : LS.Formula α).Realize v ↔ IsLinOrd (WTLe (A := A)) := by
  simp [lin, IsLinOrd, and_assoc]

end Fm
