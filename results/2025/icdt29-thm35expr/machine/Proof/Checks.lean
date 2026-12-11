import Proof.Basic
import Proof.Semantics
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

/-!
# Checking well-formedness and linearity in polynomial time

Linearity is decided by computing, for each relation symbol, the symbols reachable from it in the
dependency graph by iterating a saturation step (as in the strongly-connected-components argument
of Proposition 3.6 of the paper, but with a simpler quadratic algorithm).
-/

open Turing.MultiTapeTM Problem

namespace Proof

/-! ### Atoms as options -/

/-- The relation part of an atom. -/
def relC (φ : Atom) : Option (ℕ × List ℕ) := (Spec.atomToSum φ).getRight?

/-- The equation part of an atom. -/
def eqC (φ : Atom) : Option (ℕ × List Sym) := (Spec.atomToSum φ).getLeft?

@[simp] theorem relC_rel (R : ℕ) (ys : List ℕ) : relC (.rel R ys) = some (R, ys) := rfl
@[simp] theorem relC_eq (x : ℕ) (α : List Sym) : relC (.eq x α) = none := rfl
@[simp] theorem eqC_rel (R : ℕ) (ys : List ℕ) : eqC (.rel R ys) = none := rfl
@[simp] theorem eqC_eq (x : ℕ) (α : List Sym) : eqC (.eq x α) = some (x, α) := rfl

@[fun_prop] theorem relC_pt :
    ComputableInPolyTime relC Spec.encAtom (encOption (encPair encNat (encList encNat))) := by
  unfold relC; fun_prop

@[fun_prop] theorem eqC_pt :
    ComputableInPolyTime eqC Spec.encAtom (encOption (encPair encNat (encList Spec.encSym))) := by
  unfold eqC; fun_prop

/-! ### Well-formedness -/

/-- Whether a pattern only uses letters below `k`. -/
def patOK (k : ℕ) (α : List Sym) : Bool :=
  α.all fun s => ((Spec.symToSum s).getLeft?.map fun a => decide (a < k)).getD true

/-- Whether an atom is well formed. -/
def atomOK (k : ℕ) (rels : List (ℕ × ℕ)) (φ : Atom) : Bool :=
  ((eqC φ).map fun p => patOK k p.2).getD true &&
    ((relC φ).map fun p => rels.contains (p.1, p.2.length)).getD true

/-- Whether `x` is a variable of `φ`. -/
def inVars (x : ℕ) (φ : Atom) : Bool :=
  ((eqC φ).map fun p => x == p.1 || p.2.any fun s => (Spec.symToSum s).getRight? == some x).getD
      false ||
    ((relC φ).map fun p => p.2.contains x).getD false

/-- Whether a program is a Boolean program over `{0, …, k - 1}`. -/
def wfC (k : ℕ) (P : Program) : Bool :=
  ((P.relations.map Prod.fst).all fun r => (P.relations.map Prod.fst).count r == 1) &&
    P.relations.contains (P.ans, 0) &&
    P.rules.all fun ρ => P.relations.contains (ρ.headRel, ρ.headArgs.length) &&
      !ρ.body.isEmpty && (ρ.headArgs.all fun x => ρ.body.any fun φ => inVars x φ) &&
      ρ.body.all fun φ => atomOK k P.relations φ

theorem patOK_iff (k : ℕ) (α : List Sym) : patOK k α = true ↔ ∀ a, Sym.term a ∈ α → a < k := by
  simp only [patOK, List.all_eq_true]
  constructor
  · intro h a ha
    simpa [Spec.symToSum] using h _ ha
  · intro h s hs
    cases s with
    | term a => simpa [Spec.symToSum] using h a hs
    | var x => simp [Spec.symToSum]

theorem atomOK_iff (k : ℕ) (rels : List (ℕ × ℕ)) (φ : Atom) :
    atomOK k rels φ = true ↔ AtomWF k rels φ := by
  cases φ with
  | eq x α => simp [atomOK, AtomWF, patOK_iff]
  | rel R ys => simp [atomOK, AtomWF]

theorem inVars_iff (x : ℕ) (φ : Atom) : inVars x φ = true ↔ x ∈ φ.vars := by
  cases φ with
  | eq y α =>
    simp only [inVars, eqC_eq, Option.map_some, Option.getD_some, relC_eq, Option.map_none,
      Option.getD_none, Bool.or_false, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
      Atom.vars, List.mem_cons, patVars, List.mem_filterMap]
    constructor
    · rintro (rfl | ⟨s, hs, h⟩)
      · exact .inl rfl
      · cases s with
        | term a => simp [Spec.symToSum] at h
        | var z => simp [Spec.symToSum] at h; exact .inr ⟨_, hs, by simp [h]⟩
    · rintro (rfl | ⟨s, hs, h⟩)
      · exact .inl rfl
      · cases s with
        | term a => simp at h
        | var z => simp at h; subst h; exact .inr ⟨_, hs, by simp [Spec.symToSum]⟩
  | rel R ys => simp [inVars, Atom.vars]

theorem wfC_iff (k : ℕ) (P : Program) : wfC k P = true ↔ IsBooleanProgram k P := by
  simp only [wfC, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.contains_iff_mem,
    Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff, List.any_eq_true,
    inVars_iff, atomOK_iff, IsBooleanProgram, ne_eq]
  rw [← List.nodup_iff_count_eq_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun ρ hρ => by
      obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h3 ρ hρ
      exact ⟨a, b, c, d⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun ρ hρ => by
      obtain ⟨a, b, c, d⟩ := h3 ρ hρ
      exact ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

theorem patOK_pt (k : ℕ) :
    ComputableInPolyTime (patOK k) (encList Spec.encSym) encBool := by
  unfold patOK
  polytime

theorem atomOK_pt (k : ℕ) :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × Atom => atomOK k p.1 p.2)
      (encPair (encList (encPair encNat encNat)) Spec.encAtom) encBool := by
  have := patOK_pt k
  unfold atomOK
  polytime

theorem inVars_pt :
    ComputableInPolyTime (fun p : ℕ × Atom => inVars p.1 p.2)
      (encPair encNat Spec.encAtom) encBool := by
  unfold inVars
  polytime

/-- Whether a rule is well formed. -/
def ruleOK (k : ℕ) (rels : List (ℕ × ℕ)) (ρ : Rule) : Bool :=
  rels.contains (ρ.headRel, ρ.headArgs.length) &&
      !ρ.body.isEmpty && (ρ.headArgs.all fun x => ρ.body.any fun φ => inVars x φ) &&
      ρ.body.all fun φ => atomOK k rels φ

theorem ruleOK_pt (k : ℕ) :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × Rule => ruleOK k p.1 p.2)
      (encPair (encList (encPair encNat encNat)) Spec.encRule) encBool := by
  have h1 := atomOK_pt k
  have h2 := inVars_pt
  unfold ruleOK
  polytime

theorem wfC_eq (k : ℕ) (P : Program) : wfC k P =
    (((P.relations.map Prod.fst).all fun r => (P.relations.map Prod.fst).count r == 1) &&
      P.relations.contains (P.ans, 0) && P.rules.all fun ρ => ruleOK k P.relations ρ) := rfl

theorem wfC_pt (k : ℕ) : ComputableInPolyTime (wfC k) Spec.enc encBool := by
  have h := ruleOK_pt k
  have : wfC k = fun P => (((P.relations.map Prod.fst).all fun r =>
      (P.relations.map Prod.fst).count r == 1) &&
      P.relations.contains (P.ans, 0) && P.rules.all fun ρ => ruleOK k P.relations ρ) :=
    funext (wfC_eq k)
  rw [this]
  polytime

end Proof
