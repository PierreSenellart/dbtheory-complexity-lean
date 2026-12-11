import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure

/-!
# Uniform FO(TC) definability over a family of ordered structures

`Def M C R` says that one FO(TC) formula (over the ordered expansion of `L`) defines the family of
relations `R i` on the structures `M i`, for every index `i` satisfying `C`.
-/

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered

set_option linter.unusedVariables false

namespace PGQ

variable {L : FirstOrder.Language.{0, 0}} {ι : Type} (M : ι → Ordered.Structure L) (C : ι → Prop)

/-- Uniform definability of a family of relations by one FO(TC) formula. -/
def Def {α : Type} (R : ∀ i, (α → Fin (M i).size) → Prop) : Prop :=
  ∃ φ : Operator.Formula (language L) TC.shape [] α, ∀ i, C i → ∀ v,
    φ.Realize (M := M i) TC.interpretation Operator.RelEnv.empty v ↔ R i v

variable {M C}

theorem Def.congr {α : Type} {R R' : ∀ i, (α → Fin (M i).size) → Prop}
    (h : Def M C R) (hR : ∀ i, C i → ∀ v, R i v ↔ R' i v) : Def M C R' := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun i hi v => (hφ i hi v).trans (hR i hi v)⟩

theorem Def.not {α : Type} {R : ∀ i, (α → Fin (M i).size) → Prop} (h : Def M C R) :
    Def M C (fun i v => ¬ R i v) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨.neg φ, fun i hi v => not_congr (hφ i hi v)⟩

theorem Def.and {α : Type} {R R' : ∀ i, (α → Fin (M i).size) → Prop} (h : Def M C R)
    (h' : Def M C R') : Def M C (fun i v => R i v ∧ R' i v) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨.conj φ ψ, fun i hi v => and_congr (hφ i hi v) (hψ i hi v)⟩

theorem Def.or {α : Type} {R R' : ∀ i, (α → Fin (M i).size) → Prop} (h : Def M C R)
    (h' : Def M C R') : Def M C (fun i v => R i v ∨ R' i v) :=
  (h.not.and h'.not).not.congr fun _ _ _ => by tauto

theorem Def.imp {α : Type} {R R' : ∀ i, (α → Fin (M i).size) → Prop} (h : Def M C R)
    (h' : Def M C R') : Def M C (fun i v => R i v → R' i v) :=
  (h.and h'.not).not.congr fun _ _ _ => by tauto

theorem Def.iff {α : Type} {R R' : ∀ i, (α → Fin (M i).size) → Prop} (h : Def M C R)
    (h' : Def M C R') : Def M C (fun i v => (R i v ↔ R' i v)) :=
  ((h.imp h').and (h'.imp h)).congr fun _ _ _ => by tauto

theorem Def.ex {α : Type} {R : ∀ i, (Option α → Fin (M i).size) → Prop} (h : Def M C R) :
    Def M C (fun i v => ∃ x, R i (fun o => o.elim x v)) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨.ex φ, fun i hi v => ?_⟩
  simp only [Operator.Formula.Realize]
  exact exists_congr fun x => hφ i hi _

theorem Def.relabel {α β : Type} {R : ∀ i, (α → Fin (M i).size) → Prop} (h : Def M C R)
    (f : α → β) : Def M C (fun i (v : β → Fin (M i).size) => R i (v ∘ f)) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.relabel f, fun i hi v => ?_⟩
  rw [Operator.Formula.realize_relabel]
  exact hφ i hi _

theorem Def.top {α : Type} : Def M C (fun i (_ : α → Fin (M i).size) => True) :=
  ⟨.ofFO ⊤, fun _ _ _ => by simp [Operator.Formula.Realize]⟩

theorem Def.bot {α : Type} : Def M C (fun i (_ : α → Fin (M i).size) => False) :=
  Def.top.not.congr fun _ _ _ => by simp

theorem Def.eq {α : Type} (x y : α) : Def M C (fun _ v => v x = v y) :=
  ⟨.ofFO (Term.equal (Term.var x) (Term.var y)), fun _ _ _ => by
    simp [Operator.Formula.Realize]⟩

theorem Def.le {α : Type} (x y : α) : Def M C (fun _ v => v x ≤ v y) :=
  ⟨.ofFO (Ordered.le L (Term.var x) (Term.var y)), fun i _ v => by
    simp only [Operator.Formula.Realize]
    exact Ordered.realize_le (n := (M i).size) _ _ v⟩

theorem Def.rel {α : Type} {k : ℕ} (r : L.Relations k) (xs : Fin k → α) :
    Def M C (fun _ v => Structure.RelMap r (v ∘ xs)) :=
  ⟨.ofFO ((LHom.sumInl : L →ᴸ language L).onFormula
      (Relations.formula r (fun j => Term.var (xs j)))), fun i _ v => by
    simp only [Operator.Formula.Realize]
    rw [Ordered.realize_inputFormula (n := (M i).size), Formula.realize_rel]
    rfl⟩

theorem Def.tc {α : Type} {k : ℕ} {R : ∀ i, (α ⊕ Fin (2 * k) → Fin (M i).size) → Prop}
    (h : Def M C R) (s t : Fin k → α) :
    Def M C (fun i v => Relation.ReflTransGen
      (fun xs ys => R i (Sum.elim v (TC.pair xs ys))) (v ∘ s) (v ∘ t)) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨TC.tc φ (TC.pair (fun j => Term.var (s j)) (fun j => Term.var (t j))),
    fun i hi v => ?_⟩
  rw [TC.realize_tc_pair]
  have : (fun xs ys => φ.Realize (M := M i) TC.interpretation Operator.RelEnv.empty
      (Sum.elim v (TC.pair xs ys))) = (fun xs ys => R i (Sum.elim v (TC.pair xs ys))) := by
    funext xs ys
    exact propext (hφ i hi _)
  rw [this]
  rfl

theorem Def.exFin {α : Type} : ∀ {k : ℕ} {R : ∀ i, (α ⊕ Fin k → Fin (M i).size) → Prop},
    Def M C R → Def M C (fun i v => ∃ w : Fin k → Fin (M i).size, R i (Sum.elim v w))
  | 0, R, h => by
    refine (h.relabel (Sum.elim id Fin.elim0 : α ⊕ Fin 0 → α)).congr fun i _ v => ?_
    have e : v ∘ (Sum.elim id Fin.elim0 : α ⊕ Fin 0 → α) =
        Sum.elim v (Fin.elim0 : Fin 0 → Fin (M i).size) := by
      funext x; rcases x with x | x
      · rfl
      · exact x.elim0
    rw [e]
    constructor
    · intro hv; exact ⟨Fin.elim0, hv⟩
    · rintro ⟨w, hw⟩
      have : w = Fin.elim0 := funext fun x => x.elim0
      subst this; exact hw
  | k + 1, R, h => by
    let g : α ⊕ Fin (k + 1) → Option (α ⊕ Fin k) := fun x => match x with
      | .inl a => some (.inl a)
      | .inr j => Fin.cases none (fun j' => some (.inr j')) j
    have h1 := (h.relabel g).ex
    have h2 := Def.exFin (k := k) h1
    refine h2.congr fun i _ v => ?_
    have e : ∀ (w : Fin k → Fin (M i).size) x,
        ((fun o => o.elim x (Sum.elim v w)) ∘ g) = Sum.elim v (Fin.cons x w) := by
      intro w x; funext y
      rcases y with a | j
      · rfl
      · refine Fin.cases ?_ (fun j' => ?_) j
        · rfl
        · simp [g]
    simp only [e]
    constructor
    · rintro ⟨w, x, hw⟩; exact ⟨_, hw⟩
    · rintro ⟨w, hw⟩
      refine ⟨Fin.tail w, w 0, ?_⟩
      rwa [Fin.cons_self_tail]

theorem Def.allFin {α : Type} {k : ℕ} {R : ∀ i, (α ⊕ Fin k → Fin (M i).size) → Prop}
    (h : Def M C R) : Def M C (fun i v => ∀ w : Fin k → Fin (M i).size, R i (Sum.elim v w)) :=
  h.not.exFin.not.congr fun _ _ _ => by simp

theorem Def.exFintype {α β : Type} [Fintype β] {R : ∀ i, (α ⊕ β → Fin (M i).size) → Prop}
    (h : Def M C R) : Def M C (fun i v => ∃ w : β → Fin (M i).size, R i (Sum.elim v w)) := by
  let e := Fintype.equivFin β
  have h1 := (h.relabel (Sum.map id e)).exFin
  refine h1.congr fun i _ v => ?_
  have hc : ∀ w : Fin (Fintype.card β) → Fin (M i).size,
      Sum.elim v w ∘ Sum.map id e = Sum.elim v (w ∘ e) := by
    intro w; funext x; rcases x with x | x <;> rfl
  simp only [hc]
  constructor
  · rintro ⟨w, hw⟩; exact ⟨_, hw⟩
  · rintro ⟨w, hw⟩
    refine ⟨w ∘ e.symm, ?_⟩
    have : (w ∘ e.symm) ∘ e = w := by funext x; simp
    rwa [this]

theorem Def.allFintype {α β : Type} [Fintype β] {R : ∀ i, (α ⊕ β → Fin (M i).size) → Prop}
    (h : Def M C R) : Def M C (fun i v => ∀ w : β → Fin (M i).size, R i (Sum.elim v w)) :=
  h.not.exFintype.not.congr fun _ _ _ => by simp

/-- Finite conjunctions over `Fin m`. -/
theorem Def.finAll {α : Type} : ∀ {m : ℕ} {R : Fin m → ∀ i, (α → Fin (M i).size) → Prop},
    (∀ j, Def M C (R j)) → Def M C (fun i v => ∀ j, R j i v)
  | 0, R, _ => Def.top.congr fun _ _ _ => by simp
  | m + 1, R, h => ((h 0).and (Def.finAll (R := fun j => R j.succ) fun j => h j.succ)).congr
      fun _ _ _ => by
        constructor
        · rintro ⟨h0, hs⟩ j
          exact Fin.cases h0 hs j
        · intro h; exact ⟨h 0, fun j => h j.succ⟩

/-- Finite disjunctions over `Fin m`. -/
theorem Def.finEx {α : Type} {m : ℕ} {R : Fin m → ∀ i, (α → Fin (M i).size) → Prop}
    (h : ∀ j, Def M C (R j)) : Def M C (fun i v => ∃ j, R j i v) :=
  (Def.finAll fun j => (h j).not).not.congr fun _ _ _ => by simp

/-- Finite conjunctions over a finite type. -/
theorem Def.fintypeAll {α β : Type} [Fintype β] {R : β → ∀ i, (α → Fin (M i).size) → Prop}
    (h : ∀ j, Def M C (R j)) : Def M C (fun i v => ∀ j, R j i v) := by
  let e := Fintype.equivFin β
  refine (Def.finAll (R := fun j => R (e.symm j)) fun j => h _).congr fun _ _ _ => ?_
  constructor
  · intro h j; simpa using h (e j)
  · intro h j; exact h _

/-- Finite disjunctions over a finite type. -/
theorem Def.fintypeEx {α β : Type} [Fintype β] {R : β → ∀ i, (α → Fin (M i).size) → Prop}
    (h : ∀ j, Def M C (R j)) : Def M C (fun i v => ∃ j, R j i v) :=
  (Def.fintypeAll fun j => (h j).not).not.congr fun _ _ _ => by simp

/-- Conjunctions over a list of indices. -/
theorem Def.listAll {α β : Type} {R : β → ∀ i, (α → Fin (M i).size) → Prop} :
    ∀ (l : List β), (∀ j ∈ l, Def M C (R j)) → Def M C (fun i v => ∀ j ∈ l, R j i v)
  | [], _ => Def.top.congr fun _ _ _ => by simp
  | a :: l, h => ((h a (by simp)).and (Def.listAll l fun j hj => h j (by simp [hj]))).congr
      fun _ _ _ => by simp

theorem Def.listEx {α β : Type} {R : β → ∀ i, (α → Fin (M i).size) → Prop} (l : List β)
    (h : ∀ j ∈ l, Def M C (R j)) : Def M C (fun i v => ∃ j ∈ l, R j i v) :=
  (Def.listAll l fun j hj => (h j hj).not).not.congr fun _ _ _ => by simp

theorem Def.ofProp {α : Type} (p : Prop) : Def M C (fun i (_ : α → Fin (M i).size) => p) := by
  by_cases hp : p
  · exact Def.top.congr fun _ _ _ => by simp [hp]
  · exact Def.bot.congr fun _ _ _ => by simp [hp]

theorem Def.allTuples {β : Type} [Fintype β] {R : ∀ i, (β → Fin (M i).size) → Prop}
    (h : Def M C R) : Def M C (fun i (_ : Empty → Fin (M i).size) => ∀ w, R i w) :=
  (h.relabel (Sum.inr : β → Empty ⊕ β)).allFintype.congr fun i _ v => by rfl

theorem Def.exTuples {β : Type} [Fintype β] {R : ∀ i, (β → Fin (M i).size) → Prop}
    (h : Def M C R) : Def M C (fun i (_ : Empty → Fin (M i).size) => ∃ w, R i w) :=
  (h.relabel (Sum.inr : β → Empty ⊕ β)).exFintype.congr fun i _ v => by rfl

end PGQ
