import Spec

namespace FCD

open Problem

/-! ### Stages -/

theorem stage_succ_mono (P : Program) (w : Word) (k : ℕ) (R : RelSym) :
    stage P w k R ⊆ stage P w (k + 1) R := fun _ h => Or.inl h

theorem stage_mono (P : Program) (w : Word) {k k' : ℕ} (h : k ≤ k') (R : RelSym) :
    stage P w k R ⊆ stage P w k' R := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact ih.trans (stage_succ_mono P w _ R)

theorem atomHolds_mono (w : Word) {I I' : Interp} (hI : ∀ R, I R ⊆ I' R) (θ : Subst) (φ : Atom)
    (h : AtomHolds w I θ φ) : AtomHolds w I' θ φ := by
  cases φ with
  | eq x α => exact h
  | rel R args => exact ⟨hI R h.1, h.2⟩

theorem derive (P : Program) (w : Word) (k : ℕ) (ρ : Rule) (hρ : ρ ∈ P.rules) (θ : Subst)
    (hθ : IsWSubst P.univ w θ) (hb : ∀ φ ∈ ρ.body, AtomHolds w (stage P w k) θ φ) :
    ρ.headArgs.map θ ∈ stage P w (k + 1) ρ.head :=
  Or.inr ⟨ρ, hρ, rfl, θ, hθ, hb, rfl⟩

theorem stage_succ_cases (P : Program) (w : Word) (k : ℕ) (R : RelSym) (t : List Word)
    (h : t ∈ stage P w (k + 1) R) : t ∈ stage P w k R ∨ ∃ ρ ∈ P.rules, ρ.head = R ∧
      ∃ θ, IsWSubst P.univ w θ ∧ (∀ φ ∈ ρ.body, AtomHolds w (stage P w k) θ φ) ∧
        t = ρ.headArgs.map θ := h

theorem exists_uniform {β : Type} (l : List β) (Q : ℕ → β → Prop)
    (hmono : ∀ k k' b, k ≤ k' → Q k b → Q k' b) (h : ∀ b ∈ l, ∃ k, Q k b) :
    ∃ K, ∀ b ∈ l, Q K b := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons b l ih =>
    obtain ⟨k, hk⟩ := h b (by simp)
    obtain ⟨K, hK⟩ := ih (fun b' hb' => h b' (by simp [hb']))
    refine ⟨max k K, fun b' hb' => ?_⟩
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hmono k _ _ (le_max_left _ _) hk
    · exact hmono K _ _ (le_max_right _ _) (hK b' hb')


end FCD
