import Spec

/-!
# Counting homomorphisms of abstract conjunctive queries

Abstract atoms over a variable type `W`, and the number of satisfying assignments
`W → D.Dom`; `setEval_conc` relates it to `Spec.setEval` on concrete atoms.
-/

namespace Proof

open Problem

/-- A term of an abstract atom: a variable of `W`, `♂` or `♀`. -/
inductive ATerm (W : Type) where
  | var (w : W)
  | mars
  | venus
  deriving DecidableEq

/-- An abstract atom: a relation name and a list of abstract terms. -/
structure AAtom (W : Type) where
  rel : ℕ
  args : List (ATerm W)

variable {W W' : Type}

instance Str.instFinite (D : Str) : Finite D.Dom := D.finite

/-- Value of an abstract term under an assignment. -/
def ATerm.eval (D : Str) (f : W → D.Dom) : ATerm W → D.Dom
  | .var w => f w
  | .mars => D.mars
  | .venus => D.venus

/-- An abstract atom holds under an assignment. -/
def AAtom.HoldsF (D : Str) (f : W → D.Dom) (α : AAtom W) : Prop :=
  D.rel α.rel (α.args.map (ATerm.eval D f))

/-- Concrete term, naming variables by `ν`. -/
def ATerm.conc (ν : W → ℕ) : ATerm W → Term
  | .var w => .var (ν w)
  | .mars => .mars
  | .venus => .venus

/-- Concrete atom, naming variables by `ν`. -/
def AAtom.conc (ν : W → ℕ) (α : AAtom W) : Atom :=
  ⟨α.rel, α.args.map (ATerm.conc ν)⟩

/-- Renaming the variables of an abstract term. -/
def ATerm.map (σ : W → W') : ATerm W → ATerm W'
  | .var w => .var (σ w)
  | .mars => .mars
  | .venus => .venus

/-- Renaming the variables of an abstract atom. -/
def AAtom.map (σ : W → W') (α : AAtom W) : AAtom W' :=
  ⟨α.rel, α.args.map (ATerm.map σ)⟩

/-- The number of assignments `W → D.Dom` satisfying every atom of `S`. -/
noncomputable def cnt (D : Str) (S : Set (AAtom W)) : ℕ :=
  Nat.card {f : W → D.Dom // ∀ α ∈ S, α.HoldsF D f}

theorem ATerm.eval_map (D : Str) (σ : W → W') (f : W' → D.Dom) (t : ATerm W) :
    (t.map σ).eval D f = t.eval D (f ∘ σ) := by
  cases t <;> rfl

theorem AAtom.holdsF_map (D : Str) (σ : W → W') (f : W' → D.Dom) (α : AAtom W) :
    (α.map σ).HoldsF D f ↔ α.HoldsF D (f ∘ σ) := by
  unfold AAtom.HoldsF AAtom.map
  simp only [List.map_map]
  have : (ATerm.eval D f ∘ ATerm.map σ) = ATerm.eval D (f ∘ σ) := by
    funext t; exact ATerm.eval_map D σ f t
  rw [this]

theorem ATerm.eval_conc (D : Str) (ν : W → ℕ) (g : ℕ → D.Dom) (t : ATerm W) :
    Term.eval D g (t.conc ν) = t.eval D (g ∘ ν) := by
  cases t <;> rfl

theorem AAtom.holds_conc (D : Str) (ν : W → ℕ) (g : ℕ → D.Dom) (α : AAtom W) :
    (α.conc ν).Holds D g ↔ α.HoldsF D (g ∘ ν) := by
  unfold Atom.Holds AAtom.conc AAtom.HoldsF
  simp only [List.map_map]
  have : (Term.eval D g ∘ ATerm.conc ν) = ATerm.eval D (g ∘ ν) := by
    funext t; exact ATerm.eval_conc D ν g t
  rw [this]

theorem ATerm.conc_var_iff (ν : W → ℕ) (hν : Function.Injective ν) (t : ATerm W) (w : W) :
    t.conc ν = Term.var (ν w) ↔ t = .var w := by
  cases t with
  | var u =>
    simp only [ATerm.conc, Term.var.injEq, ATerm.var.injEq]
    exact hν.eq_iff
  | mars => simp [ATerm.conc]
  | venus => simp [ATerm.conc]

/-- **Counting through concretisation.** If the naming is injective and every variable occurs,
the number of homomorphisms of the concrete CQ is the abstract count. -/
theorem setEval_conc (D : Str) (ν : W → ℕ) (hν : Function.Injective ν) (S : Set (AAtom W))
    (hocc : ∀ w, ∃ α ∈ S, ATerm.var w ∈ α.args) :
    Spec.setEval D (AAtom.conc ν '' S) = cnt D S := by
  classical
  unfold Spec.setEval cnt
  -- the variables of the concrete CQ are the names of `W`
  have hmem : ∀ x : ℕ, (∃ α ∈ AAtom.conc ν '' S, Term.var x ∈ α.args) ↔ ∃ w, ν w = x := by
    intro x
    constructor
    · rintro ⟨_, ⟨α, -, rfl⟩, hx⟩
      simp only [AAtom.conc, List.mem_map] at hx
      obtain ⟨t, -, ht⟩ := hx
      cases t with
      | var w => exact ⟨w, by simpa [ATerm.conc] using ht⟩
      | mars => simp [ATerm.conc] at ht
      | venus => simp [ATerm.conc] at ht
    · rintro ⟨w, rfl⟩
      obtain ⟨α, hα, hw⟩ := hocc w
      exact ⟨α.conc ν, ⟨α, hα, rfl⟩, List.mem_map.mpr ⟨_, hw, rfl⟩⟩
  let VS := {x : ℕ // ∃ α ∈ AAtom.conc ν '' S, Term.var x ∈ α.args}
  let e : W ≃ VS :=
    { toFun := fun w => ⟨ν w, (hmem _).mpr ⟨w, rfl⟩⟩
      invFun := fun x => Classical.choose ((hmem x.1).mp x.2)
      left_inv := fun w => hν (Classical.choose_spec ((hmem (ν w)).mp ((hmem _).mpr ⟨w, rfl⟩)))
      right_inv := fun x => Subtype.ext (Classical.choose_spec ((hmem x.1).mp x.2)) }
  refine Nat.card_congr ?_
  refine (Equiv.subtypeEquiv (Equiv.arrowCongr e.symm (Equiv.refl _)) ?_)
  intro h
  change _ ↔ ∀ α ∈ S, α.HoldsF D (h ∘ e)
  constructor
  · rintro ⟨g, hg, hall⟩ α hα
    have := (AAtom.holds_conc D ν g α).mp (hall _ ⟨α, hα, rfl⟩)
    have hgν : g ∘ ν = h ∘ e := by
      funext w; exact hg (e w)
    rwa [hgν] at this
  · intro hall
    refine ⟨fun x => if hx : ∃ α ∈ AAtom.conc ν '' S, Term.var x ∈ α.args then h ⟨x, hx⟩
      else D.mars, fun x => by simp only []; rw [dif_pos x.2], ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    rw [AAtom.holds_conc]
    have hgν : (fun x => if hx : ∃ α ∈ AAtom.conc ν '' S, Term.var x ∈ α.args then h ⟨x, hx⟩
        else D.mars) ∘ ν = h ∘ e := by
      funext w
      simp only [Function.comp_apply]
      rw [dif_pos ((hmem _).mpr ⟨w, rfl⟩)]
      rfl
    rw [hgν]
    exact hall α hα

/-! ### Elementary properties of `cnt` -/

section Basic

variable (D : Str)

instance finite_assign [Finite W] : Finite (W → D.Dom) := by
  have := D.finite
  infer_instance

/-- Adding atoms can only decrease the count. -/
theorem cnt_le_of_subset [Finite W] {S S' : Set (AAtom W)} (h : S ⊆ S') :
    cnt D S' ≤ cnt D S := by
  unfold cnt
  exact Nat.card_le_card_of_injective (fun f => ⟨f.1, fun α hα => f.2 α (h hα)⟩)
    (fun f g hfg => Subtype.ext (by simpa using congrArg Subtype.val hfg))

/-- Adding atoms keeps the count iff every assignment satisfying the smaller set satisfies the
larger one. -/
theorem cnt_eq_iff_of_subset [Finite W] {S S' : Set (AAtom W)} (h : S ⊆ S') :
    cnt D S' = cnt D S ↔ ∀ f : W → D.Dom, (∀ α ∈ S, α.HoldsF D f) → ∀ α ∈ S', α.HoldsF D f := by
  unfold cnt
  constructor
  · intro heq f hf
    by_contra hne
    let ι : {f : W → D.Dom // ∀ α ∈ S', α.HoldsF D f} → {f : W → D.Dom // ∀ α ∈ S, α.HoldsF D f} :=
      fun g => ⟨g.1, fun α hα => g.2 α (h hα)⟩
    have hinj : Function.Injective ι := fun g g' hgg => Subtype.ext (by simpa [ι] using congrArg Subtype.val hgg)
    have hsurj : Function.Surjective ι := by
      have : Finite {f : W → D.Dom // ∀ α ∈ S, α.HoldsF D f} := Subtype.finite
      exact (Function.Injective.bijective_of_nat_card_le hinj heq.symm.le).2
    obtain ⟨g, hg⟩ := hsurj ⟨f, hf⟩
    have : g.1 = f := congrArg Subtype.val hg
    exact hne (this ▸ g.2)
  · intro hall
    exact Nat.card_congr (Equiv.subtypeEquivRight fun f =>
      ⟨fun hf α hα => hf α (h hα), fun hf => hall f hf⟩)

/-- Counting is invariant under an equivalence of the variable types. -/
theorem cnt_map_equiv (e : W ≃ W') (S : Set (AAtom W)) :
    cnt D (AAtom.map e '' S) = cnt D S := by
  unfold cnt
  refine Nat.card_congr ((Equiv.arrowCongr e (Equiv.refl _)).symm.subtypeEquiv ?_)
  intro f
  simp only [Set.forall_mem_image, AAtom.holdsF_map]
  rfl

/-- `cnt` of a set of atoms as the cardinality of a predicate. -/
theorem cnt_congr {S : Set (AAtom W)} {P : (W → D.Dom) → Prop}
    (h : ∀ f, (∀ α ∈ S, α.HoldsF D f) ↔ P f) : cnt D S = Nat.card {f : W → D.Dom // P f} :=
  Nat.card_congr (Equiv.subtypeEquivRight h)

end Basic

end Proof
