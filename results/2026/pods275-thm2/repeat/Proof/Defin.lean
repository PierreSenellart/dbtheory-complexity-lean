import Proof.Sys
import DescriptiveComplexity.OrderWalk

/-!
# Uniform first-order definability over ordered encoded sentences

`Defin P` says that the predicate `P` on assignments `α → A` is defined, uniformly over all
linearly ordered `Language.finsat`-structures `A`, by one formula of the ordered expansion.
The closure lemmas let us prove definability semantically, without writing formulas.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity FinSat

/-- The ordered expansion of the vocabulary of encoded sentences. -/
abbrev LO : Language := Language.finsat.sum Language.order

/-- A predicate on assignments, uniformly in the ordered structure. -/
abbrev UPred (α : Type) : Type 1 :=
  ∀ (A : Type) [Language.finsat.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
    (α → A) → Prop

/-- Uniform first-order definability of a predicate on assignments. -/
def Defin {α : Type} (P : UPred α) : Prop :=
  ∃ φ : LO.Formula α, ∀ (A : Type) [Language.finsat.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] (v : α → A), φ.Realize v ↔ P A v

/-- The defining formula. -/
noncomputable def Defin.formula {α : Type} {P : UPred α} (h : Defin P) : LO.Formula α :=
  Classical.choose h

theorem Defin.realize {α : Type} {P : UPred α} (h : Defin P) (A : Type)
    [Language.finsat.Structure A] [LinearOrder A] [Finite A] [Nonempty A] (v : α → A) :
    h.formula.Realize v ↔ P A v :=
  Classical.choose_spec h A v

/-- A relation symbol of the encoded sentences, in the ordered expansion. -/
def liftR {n : ℕ} (R : Language.finsat.Relations n) : LO.Relations n := Sum.inl R

namespace Defin

variable {α β : Type}

theorem congr {P Q : UPred α} (h : Defin P)
    (hPQ : ∀ (A : Type) [Language.finsat.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
      (v : α → A), P A v ↔ Q A v) : Defin Q :=
  let ⟨φ, hφ⟩ := h
  ⟨φ, fun A _ _ _ _ v => (hφ A v).trans (hPQ A v)⟩

theorem const (c : Prop) : Defin (α := α) fun _ _ _ _ _ _ => c := by
  by_cases hc : c
  · exact ⟨⊤, fun A _ _ _ _ v => by simp [hc]⟩
  · exact ⟨⊥, fun A _ _ _ _ v => by simp [hc]⟩

theorem and {P Q : UPred α} (hP : Defin P) (hQ : Defin Q) :
    Defin fun A _ _ _ _ v => P A v ∧ Q A v := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ ⊓ ψ, fun A _ _ _ _ v => by simp [hφ, hψ]⟩

theorem or {P Q : UPred α} (hP : Defin P) (hQ : Defin Q) :
    Defin fun A _ _ _ _ v => P A v ∨ Q A v := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ ⊔ ψ, fun A _ _ _ _ v => by simp [hφ, hψ]⟩

theorem not {P : UPred α} (hP : Defin P) : Defin fun A _ _ _ _ v => ¬ P A v := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨∼φ, fun A _ _ _ _ v => by simp [hφ]⟩

theorem imp {P Q : UPred α} (hP : Defin P) (hQ : Defin Q) :
    Defin fun A _ _ _ _ v => P A v → Q A v :=
  (hP.not.or hQ).congr fun A _ _ _ _ v => by tauto

theorem iff {P Q : UPred α} (hP : Defin P) (hQ : Defin Q) :
    Defin fun A _ _ _ _ v => (P A v ↔ Q A v) :=
  ((hP.imp hQ).and (hQ.imp hP)).congr fun A _ _ _ _ v => by tauto

/-- Substitution of variables. -/
theorem comp {P : UPred β} (hP : Defin P) (g : β → α) : Defin fun A _ _ _ _ v => P A (v ∘ g) := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨φ.relabel g, fun A _ _ _ _ v => by simp [hφ]⟩

/-- Existential quantification over a finite block of variables. -/
theorem exs [Finite β] {P : UPred (α ⊕ β)} (hP : Defin P) :
    Defin fun A _ _ _ _ v => ∃ w : β → A, P A (Sum.elim v w) := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨φ.iExs, fun A _ _ _ _ v => by simp [Formula.realize_iExs, hφ]⟩

/-- Universal quantification over a finite block of variables. -/
theorem alls [Finite β] {P : UPred (α ⊕ β)} (hP : Defin P) :
    Defin fun A _ _ _ _ v => ∀ w : β → A, P A (Sum.elim v w) := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨φ.iAlls, fun A _ _ _ _ v => by simp [Formula.realize_iAlls, hφ]⟩

/-- Existential quantification over one variable. -/
theorem ex {P : UPred (Option α)} (hP : Defin P) :
    Defin fun A _ _ _ _ v => ∃ a : A, P A (fun o => o.elim a v) := by
  have := (Defin.comp hP (fun o : Option α => o.elim (Sum.inr ()) Sum.inl)).exs
  refine this.congr fun A _ _ _ _ v => ?_
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w (), ?_⟩
    convert hw using 2
    rename_i o; cases o <;> rfl
  · rintro ⟨a, ha⟩
    refine ⟨fun _ => a, ?_⟩
    convert ha using 2
    rename_i o; cases o <;> rfl

/-- Universal quantification over one variable. -/
theorem all {P : UPred (Option α)} (hP : Defin P) :
    Defin fun A _ _ _ _ v => ∀ a : A, P A (fun o => o.elim a v) :=
  (hP.not.ex.not).congr fun A _ _ _ _ v => by simp

theorem eq (i j : α) : Defin fun _ _ _ _ _ v => v i = v j :=
  ⟨Term.equal (Term.var i) (Term.var j), fun A _ _ _ _ v => by simp⟩

theorem le (i j : α) : Defin fun _ _ _ _ _ v => v i ≤ v j :=
  ⟨leF i j, fun A _ _ _ _ v => by simp⟩

theorem lt (i j : α) : Defin fun _ _ _ _ _ v => v i < v j :=
  ⟨ltF i j, fun A _ _ _ _ v => by simp⟩

theorem rel₁ (R : Language.finsat.Relations 1) (i : α) :
    Defin fun _ _ _ _ _ v => RelMap R ![v i] :=
  ⟨Relations.formula₁ (liftR R) (Term.var i), fun A _ _ _ _ v => by
    show (Relations.formula₁ (liftR R) (Term.var i)).Realize v ↔ RelMap R ![v i]
    rw [Formula.realize_rel₁]; exact Iff.rfl⟩

theorem rel₂ (R : Language.finsat.Relations 2) (i j : α) :
    Defin fun _ _ _ _ _ v => RelMap R ![v i, v j] :=
  ⟨Relations.formula₂ (liftR R) (Term.var i) (Term.var j), fun A _ _ _ _ v => by
    show (Relations.formula₂ (liftR R) (Term.var i) (Term.var j)).Realize v ↔
      RelMap R ![v i, v j]
    rw [Formula.realize_rel₂]; exact Iff.rfl⟩

theorem rel₃ (R : Language.finsat.Relations 3) (i j k : α) :
    Defin fun _ _ _ _ _ v => RelMap R ![v i, v j, v k] :=
  ⟨Relations.formula (liftR R) ![Term.var i, Term.var j, Term.var k],
    fun A _ _ _ _ v => by
    show (Relations.formula (liftR R)
      ![Term.var i, Term.var j, Term.var k]).Realize v ↔ RelMap R ![v i, v j, v k]
    rw [Formula.realize_rel]
    have : (fun l => (![Term.var i, Term.var j, Term.var k] l : LO.Term α).realize v) =
        ![v i, v j, v k] := by
      funext l; fin_cases l <;> rfl
    rw [this]; exact Iff.rfl⟩

/-- Finite conjunctions. -/
theorem iInf {J : Type} [Finite J] {P : J → UPred α} (hP : ∀ j, Defin (P j)) :
    Defin fun A _ _ _ _ v => ∀ j, P j A v := by
  refine ⟨BoundedFormula.iInf fun j => (hP j).formula, fun A _ _ _ _ v => ?_⟩
  simp only [Formula.Realize, BoundedFormula.realize_iInf]
  exact forall_congr' fun j => (hP j).realize A v

/-- Finite disjunctions. -/
theorem iSup {J : Type} [Finite J] {P : J → UPred α} (hP : ∀ j, Defin (P j)) :
    Defin fun A _ _ _ _ v => ∃ j, P j A v := by
  refine ⟨BoundedFormula.iSup fun j => (hP j).formula, fun A _ _ _ _ v => ?_⟩
  simp only [Formula.Realize, BoundedFormula.realize_iSup]
  exact exists_congr fun j => (hP j).realize A v

/-- A case split on a fixed proposition. -/
theorem ite (c : Prop) [Decidable c] {P Q : UPred α} (hP : Defin P) (hQ : Defin Q) :
    Defin fun A _ _ _ _ v => if c then P A v else Q A v := by
  by_cases hc : c
  · simp only [if_pos hc]; exact hP
  · simp only [if_neg hc]; exact hQ

end Defin

end Proof
