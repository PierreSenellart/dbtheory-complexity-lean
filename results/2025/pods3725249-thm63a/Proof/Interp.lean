import Proof.Model
import DescriptiveComplexity.Problems.CycleCover.Completeness
import DescriptiveComplexity.Counting.Restrict

/-!
# The reduction as a first-order interpretation

From a digraph (with a linear order, unused), the instance of `Proof.Model` is defined in
dimension `2`, one tag per kind of element.
-/

set_option linter.unusedSimpArgs false

namespace Proof

open FirstOrder Language Structure Spec DescriptiveComplexity

/-- The tags of the interpretation, one per kind of element. -/
inductive Tag : Type
  | rel | p0 | p1 | vx | vy | ca | cb | br | lp | ed | lf
  deriving DecidableEq

instance : Fintype Tag where
  elems := {.rel, .p0, .p1, .vx, .vy, .ca, .cb, .br, .lp, .ed, .lf}
  complete x := by cases x <;> simp

/-- The ordered vocabulary of digraphs. -/
abbrev LO : Language := Language.digraph.sum Language.order

/-- Equality of two variables. -/
def eqF {α : Type} (a b : α) : LO.Formula α := (Term.var a).equal (Term.var b)

/-- An arc between two variables. -/
def arcF {α : Type} (a b : α) : LO.Formula α :=
  LHom.sumInl.onFormula (Relations.formula₂ dgArc (Term.var a) (Term.var b))

/-- Some arc leaves the variable. -/
def outF {α : Type} (a : α) : LO.Formula α :=
  LHom.sumInl.onFormula (BoundedFormula.ex
    (Relations.boundedFormula₂ dgArc (Term.var (Sum.inl a)) (Term.var (Sum.inr 0))) :
      Language.digraph.Formula α)

section Realize

variable {A : Type} [Language.digraph.Structure A] [LinearOrder A]

@[simp] theorem realize_eqF {α : Type} (a b : α) (v : α → A) :
    (eqF a b).Realize v ↔ v a = v b := by
  simp [eqF]

@[simp] theorem realize_arcF {α : Type} (a b : α) (v : α → A) :
    (arcF a b).Realize v ↔ DGArc (v a) (v b) := by
  simp [arcF, LHom.realize_onFormula, Formula.realize_rel₂, DGArc]

@[simp] theorem realize_outF {α : Type} (a : α) (v : α → A) :
    (outF a).Realize v ↔ ∃ j, DGArc (v a) j := by
  rw [outF, LHom.realize_onFormula]
  simp [Formula.Realize, BoundedFormula.realize_rel₂, DGArc, Fin.snoc]

end Realize

/-- Domain formulas: one element per vertex for most tags. -/
def domF : Tag → LO.Formula (Fin 2)
  | .ca => eqF 0 1 ⊓ outF 0
  | .lp => ∼(eqF 0 1)
  | .ed => arcF 0 1
  | .lf => ⊤
  | _ => eqF 0 1

/-- The defining formula of `hasPos`. -/
def hasPosF : Tag → Tag → LO.Formula (Fin 2 × Fin 2)
  | .rel, .p0 => eqF (0, 0) (1, 0)
  | .rel, .p1 => eqF (0, 0) (1, 0)
  | _, _ => ⊥

/-- The defining formula of `relOf`. -/
def relOfF : Tag → Tag → LO.Formula (Fin 2 × Fin 2)
  | .br, .rel => eqF (0, 0) (1, 0)
  | .lp, .rel => eqF (0, 1) (1, 0)
  | .ed, .rel => eqF (0, 0) (1, 0)
  | .lf, .rel => eqF (0, 0) (1, 0)
  | _, _ => ⊥

/-- The defining formula of `arg`. -/
def argF : Tag → Tag → Tag → LO.Formula (Fin 3 × Fin 2)
  | .br, .p0, .vx => eqF (0, 0) (1, 0) ⊓ eqF (0, 0) (2, 0)
  | .br, .p1, .vy => eqF (0, 0) (1, 0) ⊓ eqF (0, 0) (2, 0)
  | .lp, .p0, .vy => eqF (0, 1) (1, 0) ⊓ eqF (0, 0) (2, 0)
  | .lp, .p1, .vy => eqF (0, 1) (1, 0) ⊓ eqF (0, 0) (2, 0)
  | .ed, .p0, .ca => eqF (0, 0) (1, 0) ⊓ eqF (0, 0) (2, 0)
  | .ed, .p1, .cb => eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (2, 0)
  | .lf, .p0, .cb => eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (2, 0)
  | .lf, .p1, .cb => eqF (0, 0) (1, 0) ⊓ eqF (0, 1) (2, 0)
  | _, _, _ => ⊥

/-- A unary sort, as a set of tags. -/
def sortF {n : ℕ} (P : Tag → Bool) (t : Tag) : LO.Formula (Fin n × Fin 2) :=
  if P t then ⊤ else ⊥

/-- The interpretation. -/
def interp : RelFOInterpretation LO Spec.L Tag 2 where
  relFormula {n} R :=
    match n, R with
    | _, .rel => fun t => sortF (fun t => t == .rel) (t 0)
    | _, .pos => fun t => sortF (fun t => t == .p0 || t == .p1) (t 0)
    | _, .var => fun t => sortF (fun t => t == .vx || t == .vy) (t 0)
    | _, .cst => fun t => sortF (fun t => t == .ca || t == .cb) (t 0)
    | _, .atom => fun t => sortF (fun t => t == .br || t == .lp) (t 0)
    | _, .fact => fun t => sortF (fun t => t == .ed || t == .lf) (t 0)
    | _, .hasPos => fun t => hasPosF (t 0) (t 1)
    | _, .relOf => fun t => relOfF (t 0) (t 1)
    | _, .arg => fun t => argF (t 0) (t 1) (t 2)
  domFormula := domF

section Equiv

variable {A : Type} [Language.digraph.Structure A] [LinearOrder A]

variable (A) in
/-- The arcs of the digraph. -/
abbrev arcA : A → A → Prop := fun a b => DGArc a b

theorem dom_diag {t : Tag} {w : Fin 2 → A} (h : (domF t).Realize w)
    (ht : t ≠ .ca ∧ t ≠ .lp ∧ t ≠ .ed ∧ t ≠ .lf) : w 0 = w 1 := by
  cases t <;> simp_all [domF]

theorem dom_ca {w : Fin 2 → A} (h : (domF .ca).Realize w) : w 0 = w 1 ∧ ∃ j, DGArc (w 0) j := by
  simpa [domF] using h

theorem dom_lp {w : Fin 2 → A} (h : (domF .lp).Realize w) : w 0 ≠ w 1 := by
  simpa [domF] using h

theorem dom_ed {w : Fin 2 → A} (h : (domF .ed).Realize w) : DGArc (w 0) (w 1) := by
  simpa [domF] using h

/-- Reading an element of the interpreted structure. -/
def toE : interp.MapRel A → E (arcA A)
  | ⟨(.rel, w), _⟩ => .rel (w 0)
  | ⟨(.p0, w), _⟩ => .p0 (w 0)
  | ⟨(.p1, w), _⟩ => .p1 (w 0)
  | ⟨(.vx, w), _⟩ => .vx (w 0)
  | ⟨(.vy, w), _⟩ => .vy (w 0)
  | ⟨(.ca, w), h⟩ => .ca (w 0) (dom_ca h).2
  | ⟨(.cb, w), _⟩ => .cb (w 0)
  | ⟨(.br, w), _⟩ => .br (w 0)
  | ⟨(.lp, w), h⟩ => .lp (w 0) (w 1) (dom_lp h)
  | ⟨(.ed, w), h⟩ => .ed (w 0) (w 1) (dom_ed h)
  | ⟨(.lf, w), _⟩ => .lf (w 0) (w 1)

/-- Building an element of the interpreted structure. -/
def ofE : E (arcA A) → interp.MapRel A
  | .rel k => ⟨(.rel, ![k, k]), by simp [interp, domF]⟩
  | .p0 k => ⟨(.p0, ![k, k]), by simp [interp, domF]⟩
  | .p1 k => ⟨(.p1, ![k, k]), by simp [interp, domF]⟩
  | .vx k => ⟨(.vx, ![k, k]), by simp [interp, domF]⟩
  | .vy k => ⟨(.vy, ![k, k]), by simp [interp, domF]⟩
  | .ca k h => ⟨(.ca, ![k, k]), by simpa [interp, domF] using h⟩
  | .cb k => ⟨(.cb, ![k, k]), by simp [interp, domF]⟩
  | .br k => ⟨(.br, ![k, k]), by simp [interp, domF]⟩
  | .lp i k h => ⟨(.lp, ![i, k]), by simpa [interp, domF] using h⟩
  | .ed i j h => ⟨(.ed, ![i, j]), by simpa [interp, domF] using h⟩
  | .lf k j => ⟨(.lf, ![k, j]), by simp [interp, domF]⟩

omit [Language.digraph.Structure A] [LinearOrder A] in
theorem fin2_eq (w : Fin 2 → A) : w = ![w 0, w 1] := by
  funext i; fin_cases i <;> rfl

theorem ofE_toE (x : interp.MapRel A) : ofE (toE x) = x := by
  obtain ⟨⟨t, w⟩, h⟩ := x
  change (domF t).Realize w at h
  cases t <;> apply Subtype.ext <;> simp only [toE, ofE, Prod.mk.injEq, true_and]
  all_goals first
    | (funext i; fin_cases i <;> rfl)
    | (have h01 : w 0 = w 1 := by
          simp only [domF, realize_eqF, Formula.realize_inf] at h
          first | exact h | exact h.1
       funext i; fin_cases i <;> simp [h01])

theorem toE_ofE (e : E (arcA A)) : toE (ofE e) = e := by
  cases e <;> rfl
set_option maxHeartbeats 4000000 in
theorem arg_pres (x0 x1 x2 : interp.MapRel A) :
    (argF x0.1.1 x1.1.1 x2.1.1).Realize (fun p => (![x0, x1, x2] p.1).1.2 p.2) ↔
      argE (toE x0) (toE x1) (toE x2) := by
  obtain ⟨⟨t0, w0⟩, h0⟩ := x0
  obtain ⟨⟨t1, w1⟩, h1⟩ := x1
  obtain ⟨⟨t2, w2⟩, h2⟩ := x2
  cases t0 <;> (try (simp [argF, argE, toE, sig]; done)) <;>
    cases t1 <;> (try (simp [argF, argE, toE, sig]; done)) <;>
    cases t2 <;> simp [argF, argE, toE, sig]

theorem hasPos_pres (x0 x1 : interp.MapRel A) :
    (hasPosF x0.1.1 x1.1.1).Realize (fun p => (![x0, x1] p.1).1.2 p.2) ↔
      hasPosE (toE x0) (toE x1) := by
  obtain ⟨⟨t0, w0⟩, h0⟩ := x0
  obtain ⟨⟨t1, w1⟩, h1⟩ := x1
  cases t0 <;> cases t1 <;> simp [hasPosF, hasPosE, toE, eq_comm]

theorem relOf_pres (x0 x1 : interp.MapRel A) :
    (relOfF x0.1.1 x1.1.1).Realize (fun p => (![x0, x1] p.1).1.2 p.2) ↔
      relOfE (toE x0) (toE x1) := by
  obtain ⟨⟨t0, w0⟩, h0⟩ := x0
  obtain ⟨⟨t1, w1⟩, h1⟩ := x1
  cases t0 <;> (try (simp [relOfF, relOfE, toE, sig]; done)) <;>
    cases t1 <;> simp [relOfF, relOfE, toE, sig, eq_comm]

theorem realize_sortF {n : ℕ} (P : Tag → Bool) (t : Tag) (v : Fin n × Fin 2 → A) :
    (sortF P t).Realize v ↔ P t = true := by
  unfold sortF; split_ifs with h <;> simp [h]

theorem fin3_eq {X : Type} (xs : Fin 3 → X) : xs = ![xs 0, xs 1, xs 2] := by
  funext i; fin_cases i <;> rfl

theorem fin2_eq' {X : Type} (xs : Fin 2 → X) : xs = ![xs 0, xs 1] := by
  funext i; fin_cases i <;> rfl

/-- The interpreted structure is the model. -/
def equivE : interp.MapRel A ≃[L] E (arcA A) where
  toFun := toE
  invFun := ofE
  left_inv := ofE_toE
  right_inv := toE_ofE
  map_fun' f := isEmptyElim f
  map_rel' {n} R xs := by
    cases R
    case arg =>
      change argE (toE (xs 0)) (toE (xs 1)) (toE (xs 2)) ↔
        (argF (xs 0).1.1 (xs 1).1.1 (xs 2).1.1).Realize (fun p => (xs p.1).1.2 p.2)
      conv_rhs => rw [fin3_eq xs]
      exact (arg_pres _ _ _).symm
    case hasPos =>
      change hasPosE (toE (xs 0)) (toE (xs 1)) ↔
        (hasPosF (xs 0).1.1 (xs 1).1.1).Realize (fun p => (xs p.1).1.2 p.2)
      conv_rhs => rw [fin2_eq' xs]
      exact (hasPos_pres _ _).symm
    case relOf =>
      change relOfE (toE (xs 0)) (toE (xs 1)) ↔
        (relOfF (xs 0).1.1 (xs 1).1.1).Realize (fun p => (xs p.1).1.2 p.2)
      conv_rhs => rw [fin2_eq' xs]
      exact (relOf_pres _ _).symm
    case rel =>
      change isRelE (toE (xs 0)) ↔
        (sortF (n := 1) (fun t => t == .rel) (xs 0).1.1).Realize (fun p => (xs p.1).1.2 p.2)
      rw [realize_sortF]
      generalize xs 0 = x
      obtain ⟨⟨t, w⟩, h⟩ := x
      cases t <;> simp [toE, isRelE]
    case pos =>
      change isPosE (toE (xs 0)) ↔
        (sortF (n := 1) (fun t => t == .p0 || t == .p1) (xs 0).1.1).Realize (fun p => (xs p.1).1.2 p.2)
      rw [realize_sortF]
      generalize xs 0 = x
      obtain ⟨⟨t, w⟩, h⟩ := x
      cases t <;> simp [toE, isPosE]
    case var =>
      change isVarE (toE (xs 0)) ↔
        (sortF (n := 1) (fun t => t == .vx || t == .vy) (xs 0).1.1).Realize (fun p => (xs p.1).1.2 p.2)
      rw [realize_sortF]
      generalize xs 0 = x
      obtain ⟨⟨t, w⟩, h⟩ := x
      cases t <;> simp [toE, isVarE]
    case cst =>
      change isCstE (toE (xs 0)) ↔
        (sortF (n := 1) (fun t => t == .ca || t == .cb) (xs 0).1.1).Realize (fun p => (xs p.1).1.2 p.2)
      rw [realize_sortF]
      generalize xs 0 = x
      obtain ⟨⟨t, w⟩, h⟩ := x
      cases t <;> simp [toE, isCstE]
    case atom =>
      change isAtomE (toE (xs 0)) ↔
        (sortF (n := 1) (fun t => t == .br || t == .lp) (xs 0).1.1).Realize (fun p => (xs p.1).1.2 p.2)
      rw [realize_sortF]
      generalize xs 0 = x
      obtain ⟨⟨t, w⟩, h⟩ := x
      cases t <;> simp [toE, isAtomE]
    case fact =>
      change isFactE (toE (xs 0)) ↔
        (sortF (n := 1) (fun t => t == .ed || t == .lf) (xs 0).1.1).Realize (fun p => (xs p.1).1.2 p.2)
      rw [realize_sortF]
      generalize xs 0 = x
      obtain ⟨⟨t, w⟩, h⟩ := x
      cases t <;> simp [toE, isFactE]

end Equiv

end Proof
