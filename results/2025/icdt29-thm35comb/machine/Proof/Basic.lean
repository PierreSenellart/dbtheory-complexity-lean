import Problem

/-!
# Basic facts about the semantics of `Problem`
-/

open Problem

namespace ProofBasic

/-- The conditions under which a rule `r` and a substitution `θ` produce a fact. -/
def RuleHolds (P : Program) (w : Word) (r : Rule) (θ : ℕ → Word) : Prop :=
  θ P.univ = w ∧ (∀ x ∈ r.bodyVars, θ x <:+: w) ∧
    (∀ x α, Atom.eq x α ∈ r.body → θ x = applySubst θ α ∧ θ x <:+: w ∧ applySubst θ α <:+: w) ∧
    (∀ R ys, Atom.rel R ys ∈ r.body → ∀ y ∈ ys, θ y <:+: w) ∧
    (∀ R ys, Atom.rel R ys ∈ r.body → Derives P w R (ys.map θ))

/-- Inversion of `Derives`. -/
theorem derives_iff {P : Program} {w : Word} {R : ℕ} {t : List Word} :
    Derives P w R t ↔ ∃ r ∈ P.rules, ∃ θ : ℕ → Word, r.headRel = R ∧ r.headArgs.map θ = t ∧
      RuleHolds P w r θ := by
  constructor
  · intro h
    cases h with
    | rule r θ hr hu hv he hf hd => exact ⟨r, hr, θ, rfl, rfl, hu, hv, he, hf, hd⟩
  · rintro ⟨r, hr, θ, rfl, rfl, hu, hv, he, hf, hd⟩
    exact Derives.rule r θ hr hu hv he hf hd

theorem mem_bodyVars {r : Rule} {x : ℕ} : x ∈ r.bodyVars ↔ ∃ φ ∈ r.body, x ∈ φ.vars := by
  simp [Rule.bodyVars]

@[simp] theorem applySubst_nil (θ : ℕ → Word) : applySubst θ [] = [] := rfl

@[simp] theorem applySubst_cons_var (θ : ℕ → Word) (x : ℕ) (α : Pattern) :
    applySubst θ (.var x :: α) = θ x ++ applySubst θ α := by
  simp [applySubst]

@[simp] theorem applySubst_cons_term (θ : ℕ → Word) (a : ℕ) (α : Pattern) :
    applySubst θ (.term a :: α) = a :: applySubst θ α := by
  simp [applySubst]

end ProofBasic
