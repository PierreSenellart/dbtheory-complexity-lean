import CslibFrontier.Logics.FirstOrder.Ordered.TransitiveClosure
import CslibFrontier.Logics.FirstOrder.Ordered.Addition

/-!
# A definability calculus for FO(TC) over canonically ordered structures

`Def α P` says that the family of predicates `P M` (one for each ordered structure `M`, on
assignments of the variables `α`) is defined by one FO(TC) formula, uniformly in `M`.
-/

open FirstOrder Language Cslib.Logic.FO Cslib.Logic.FO.Ordered

namespace Proof.FO

variable {L : Language.{0, 0}}

/-- The type of FO(TC) formulas over the ordered expansion of `L`. -/
abbrev Fml (L : Language.{0, 0}) (α : Type) := Operator.Formula (language L) TC.shape [] α

/-- Realization of a formula in an ordered structure. -/
def Fml.R {α : Type} (φ : Fml L α) (M : Ordered.Structure L) (v : α → M) : Prop :=
  φ.Realize (M := M) TC.interpretation Operator.RelEnv.empty v

/-- `P` is defined by one FO(TC) formula, uniformly over ordered structures. -/
def Def (L : Language.{0, 0}) (α : Type) (P : ∀ M : Ordered.Structure L, (α → M) → Prop) :
    Prop :=
  ∃ φ : Fml L α, ∀ (M : Ordered.Structure L) (v : α → M), φ.R M v ↔ P M v

namespace Def

variable {α β : Type} {P Q : ∀ M : Ordered.Structure L, (α → M) → Prop}

theorem congr (h : Def L α P) (hPQ : ∀ M v, P M v ↔ Q M v) : Def L α Q :=
  let ⟨φ, hφ⟩ := h
  ⟨φ, fun M v => (hφ M v).trans (hPQ M v)⟩

theorem not (h : Def L α P) : Def L α fun M v => ¬ P M v :=
  let ⟨φ, hφ⟩ := h
  ⟨.neg φ, fun M v => not_congr (hφ M v)⟩

theorem and (h : Def L α P) (h' : Def L α Q) : Def L α fun M v => P M v ∧ Q M v :=
  let ⟨φ, hφ⟩ := h
  let ⟨ψ, hψ⟩ := h'
  ⟨.conj φ ψ, fun M v => and_congr (hφ M v) (hψ M v)⟩

theorem or (h : Def L α P) (h' : Def L α Q) : Def L α fun M v => P M v ∨ Q M v :=
  (((h.not).and (h'.not)).not).congr fun M v => by tauto

theorem imp (h : Def L α P) (h' : Def L α Q) : Def L α fun M v => P M v → Q M v :=
  ((h.not).or h').congr fun M v => by tauto

theorem iff (h : Def L α P) (h' : Def L α Q) : Def L α fun M v => (P M v ↔ Q M v) :=
  ((h.imp h').and (h'.imp h)).congr fun M v => by tauto

theorem true_ : Def L α fun _ _ => True :=
  ⟨.ofFO ⊤, fun _ _ => by simp [Fml.R, Operator.Formula.Realize]⟩

theorem false_ : Def L α fun _ _ => False :=
  (true_ (L := L) (α := α)).not.congr fun _ _ => by simp

theorem ofProp (p : Prop) : Def L α fun _ _ => p := by
  by_cases hp : p
  · exact true_.congr fun _ _ => by simp [hp]
  · exact false_.congr fun _ _ => by simp [hp]

/-- Existential quantification over one new variable. -/
theorem ex {P : ∀ M : Ordered.Structure L, (Option α → M) → Prop} (h : Def L (Option α) P) :
    Def L α fun M v => ∃ x : M, P M (fun o => Option.elim o x v) :=
  let ⟨φ, hφ⟩ := h
  ⟨.ex φ, fun M v => by
    simp only [Fml.R, Operator.Formula.Realize] at hφ ⊢
    exact exists_congr fun x => hφ M _⟩

/-- Relabeling of the free variables. -/
theorem relabel {P : ∀ M : Ordered.Structure L, (α → M) → Prop} (h : Def L α P) (f : α → β) :
    Def L β fun M v => P M (v ∘ f) :=
  let ⟨φ, hφ⟩ := h
  ⟨φ.relabel f, fun M v => by
    simp only [Fml.R] at hφ ⊢
    rw [Operator.Formula.realize_relabel]
    exact hφ M _⟩

/-- Universal quantification over one new variable. -/
theorem all {P : ∀ M : Ordered.Structure L, (Option α → M) → Prop} (h : Def L (Option α) P) :
    Def L α fun M v => ∀ x : M, P M (fun o => Option.elim o x v) :=
  (h.not.ex.not).congr fun M v => by simp

/-- Existential quantification over a tuple of new variables. -/
theorem exs {k : ℕ} {P : ∀ M : Ordered.Structure L, (α ⊕ Fin k → M) → Prop}
    (h : Def L (α ⊕ Fin k) P) :
    Def L α fun M v => ∃ xs : Fin k → M, P M (Sum.elim v xs) :=
  let ⟨φ, hφ⟩ := h
  ⟨φ.exs k, fun M v => by
    simp only [Fml.R] at hφ ⊢
    rw [Operator.Formula.realize_exs]
    exact exists_congr fun xs => hφ M _⟩

/-- Universal quantification over a tuple of new variables. -/
theorem alls {k : ℕ} {P : ∀ M : Ordered.Structure L, (α ⊕ Fin k → M) → Prop}
    (h : Def L (α ⊕ Fin k) P) :
    Def L α fun M v => ∀ xs : Fin k → M, P M (Sum.elim v xs) :=
  (h.not.exs.not).congr fun M v => by simp

/-- Reflexive transitive closure on `k`-tuples, between two tuples of variables. -/
theorem tc {k : ℕ} {P : ∀ M : Ordered.Structure L, (α ⊕ Fin (2 * k) → M) → Prop}
    (h : Def L (α ⊕ Fin (2 * k)) P) (s t : Fin k → α) :
    Def L α fun M v => Relation.ReflTransGen (fun xs ys => P M (Sum.elim v (TC.pair xs ys)))
      (v ∘ s) (v ∘ t) :=
  let ⟨φ, hφ⟩ := h
  ⟨TC.tc φ (TC.pair (fun i => .var (s i)) (fun i => .var (t i))), fun M v => by
    simp only [Fml.R] at hφ ⊢
    rw [TC.realize_tc_pair]
    have : (fun us vs => φ.Realize TC.interpretation Operator.RelEnv.empty
        (Sum.elim v (TC.pair us vs))) = fun xs ys => P M (Sum.elim v (TC.pair xs ys)) := by
      funext us vs; exact propext (hφ M _)
    rw [this]
    rfl⟩

/-! ### Atomic predicates -/

theorem eq (a b : α) : Def L α fun _ v => v a = v b :=
  ⟨.ofFO ((Term.var a).equal (Term.var b)), fun M v => by
    simp only [Fml.R, Operator.Formula.Realize, Formula.realize_equal, Term.realize_var]⟩

theorem le (a b : α) : Def L α fun _ v => v a ≤ v b :=
  ⟨.ofFO (Ordered.le L (Term.var a) (Term.var b)), fun M v => by
    simp only [Fml.R, Operator.Formula.Realize, Ordered.realize_le, Term.realize_var]⟩

theorem lt (a b : α) : Def L α fun _ v => v a < v b :=
  (le (L := L) b a).not.congr fun _ _ => not_le

theorem bit (a b : α) : Def L α fun _ v => (v a).val.testBit (v b).val = true :=
  ⟨.ofFO (Ordered.bit L (Term.var a) (Term.var b)), fun M v => by
    simp only [Fml.R, Operator.Formula.Realize, Ordered.realize_bit, Term.realize_var]⟩

theorem isZero (a : α) : Def L α fun _ v => (v a).val = 0 :=
  ⟨.ofFO ((Term.var a).equal (Ordered.zero L)), fun M v => by
    simp only [Fml.R, Operator.Formula.Realize, Formula.realize_equal, Term.realize_var]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact Fin.ext (by rw [h]; rfl)⟩

theorem isOne (a : α) : Def L α fun _ v => (v a).val = 1 :=
  ⟨.ofFO ((Term.var a).equal (Ordered.one L)), fun M v => by
    simp only [Fml.R, Operator.Formula.Realize, Formula.realize_equal, Term.realize_var]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact Fin.ext (by rw [h]; rfl)⟩

theorem isMax (a : α) : Def L α fun M v => (v a).val = M.size - 1 :=
  ⟨.ofFO ((Term.var a).equal (Ordered.max L)), fun M v => by
    simp only [Fml.R, Operator.Formula.Realize, Formula.realize_equal, Term.realize_var]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact Fin.ext (by rw [h]; rfl)⟩

theorem add (a b c : α) : Def L α fun _ v => (v a).val + (v b).val = (v c).val :=
  ⟨.ofFO ((addition L).relabel ![a, b, c]), fun M v => by
    simp only [Fml.R, Operator.Formula.Realize, Formula.realize_relabel]
    rw [realize_addition]
    simp⟩

theorem rel (R : L.Relations 1) (a : α) :
    Def L α fun M v => Structure.RelMap (L := L) (M := M) R ![v a] :=
  ⟨.ofFO (((LHom.sumInl : L →ᴸ language L).onRelation R).formula₁ (Term.var a)), fun M v => by
    simp only [Fml.R, Operator.Formula.Realize, Formula.realize_rel₁, Term.realize_var]
    rfl⟩

/-! ### Finite connectives -/

theorem list_or {ι : Type} (l : List ι) {P : ι → ∀ M : Ordered.Structure L, (α → M) → Prop}
    (h : ∀ i ∈ l, Def L α (P i)) : Def L α fun M v => ∃ i ∈ l, P i M v := by
  induction l with
  | nil => exact false_.congr fun _ _ => by simp
  | cons i l ih =>
    exact ((h i (by simp)).or (ih fun j hj => h j (by simp [hj]))).congr fun _ _ => by simp

theorem list_and {ι : Type} (l : List ι) {P : ι → ∀ M : Ordered.Structure L, (α → M) → Prop}
    (h : ∀ i ∈ l, Def L α (P i)) : Def L α fun M v => ∀ i ∈ l, P i M v := by
  induction l with
  | nil => exact true_.congr fun _ _ => by simp
  | cons i l ih =>
    exact ((h i (by simp)).and (ih fun j hj => h j (by simp [hj]))).congr fun _ _ => by simp

theorem fin_or {n : ℕ} {P : Fin n → ∀ M : Ordered.Structure L, (α → M) → Prop}
    (h : ∀ i, Def L α (P i)) : Def L α fun M v => ∃ i, P i M v :=
  (list_or (List.finRange n) fun i _ => h i).congr fun _ _ => by simp

theorem fin_and {n : ℕ} {P : Fin n → ∀ M : Ordered.Structure L, (α → M) → Prop}
    (h : ∀ i, Def L α (P i)) : Def L α fun M v => ∀ i, P i M v :=
  (list_and (List.finRange n) fun i _ => h i).congr fun _ _ => by simp

/-- Use a predicate with one distinguished variable at another variable. -/
theorem atVar {γ : Type} {X : ∀ M : Ordered.Structure L, (α → M) → M → Prop}
    (h : Def L (Option α) fun M v => X M (v ∘ some) (v none)) (g : α → γ) (b : γ) :
    Def L γ fun M v => X M (v ∘ g) (v b) :=
  (h.relabel (fun o => Option.elim o b g)).congr fun M v => Iff.rfl

end Def

end Proof.FO
