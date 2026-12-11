import Problem

/-!
# Basic facts about the semantics of FC-Datalog programs
-/

open Problem

namespace Proof

/-- The body of a rule is satisfied by `θ`, given the derived relations. -/
def BodyOK (P : Program) (w : List ℕ) (θ : ℕ → List ℕ) (body : List Atom) : Prop :=
  (∀ x α, Atom.eq x α ∈ body → θ x = applySubst θ α) ∧
    (∀ R ys, Atom.rel R ys ∈ body → Derived P w R (ys.map θ))

theorem derived_iff {P : Program} {w : List ℕ} {R : ℕ} {t : List (List ℕ)} :
    Derived P w R t ↔ ∃ ρ ∈ P.rules, ρ.headRel = R ∧ ∃ θ : ℕ → List ℕ, θ P.univVar = w ∧
      (∀ x, θ x <:+: w) ∧ BodyOK P w θ ρ.body ∧ t = ρ.headArgs.map θ := by
  constructor
  · rintro ⟨ρ, hρ, θ, hu, hf, heq, -, hrel⟩
    exact ⟨ρ, hρ, rfl, θ, hu, hf, ⟨fun x α h => (heq x α h).1, hrel⟩, rfl⟩
  · rintro ⟨ρ, hρ, rfl, θ, hu, hf, ⟨heq, hrel⟩, rfl⟩
    refine Derived.rule ρ hρ θ hu hf (fun x α h => ⟨heq x α h, hf x, ?_⟩)
      (fun _ _ _ y _ => hf y) hrel
    rw [← heq x α h]
    exact hf x

theorem bodyOK_append {P : Program} {w : List ℕ} {θ : ℕ → List ℕ} {b₁ b₂ : List Atom} :
    BodyOK P w θ (b₁ ++ b₂) ↔ BodyOK P w θ b₁ ∧ BodyOK P w θ b₂ := by
  simp only [BodyOK, List.mem_append]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun x α h => h1 x α (.inl h), fun R ys h => h2 R ys (.inl h)⟩,
      ⟨fun x α h => h1 x α (.inr h), fun R ys h => h2 R ys (.inr h)⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨fun x α h => h.elim (h1 x α) (h3 x α), fun R ys h => h.elim (h2 R ys) (h4 R ys)⟩

theorem bodyOK_cons {P : Program} {w : List ℕ} {θ : ℕ → List ℕ} {φ : Atom} {b : List Atom} :
    BodyOK P w θ (φ :: b) ↔ BodyOK P w θ [φ] ∧ BodyOK P w θ b :=
  bodyOK_append (b₁ := [φ])

@[simp] theorem bodyOK_nil {P : Program} {w : List ℕ} {θ : ℕ → List ℕ} :
    BodyOK P w θ [] := ⟨by simp, by simp⟩

@[simp] theorem bodyOK_eq {P : Program} {w : List ℕ} {θ : ℕ → List ℕ} {x : ℕ} {α : List Sym} :
    BodyOK P w θ [Atom.eq x α] ↔ θ x = applySubst θ α := by
  simp [BodyOK]

@[simp] theorem bodyOK_rel {P : Program} {w : List ℕ} {θ : ℕ → List ℕ} {R : ℕ} {ys : List ℕ} :
    BodyOK P w θ [Atom.rel R ys] ↔ Derived P w R (ys.map θ) := by
  simp [BodyOK]

end Proof
