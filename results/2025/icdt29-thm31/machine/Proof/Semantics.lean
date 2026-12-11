import Problem

/-!
# Generic facts about the fixed-point semantics of `Problem`
-/

namespace FCProof

open Problem

/-- The union of all stages. -/
def E (P : Program) (w : Word) : Interp := fun R => {t | ∃ n, t ∈ stage P w n R}

theorem stage_succ_sub (P : Program) (w : Word) (n : ℕ) (R : RelSym) :
    stage P w n R ⊆ stage P w (n + 1) R := fun _ h => Or.inl h

theorem stage_mono (P : Program) (w : Word) {n n' : ℕ} (h : n ≤ n') (R : RelSym) :
    stage P w n R ⊆ stage P w n' R := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (stage_succ_sub P w _ R)

theorem atomHolds_mono {w : Word} {I J : Interp} (hIJ : ∀ R, I R ⊆ J R) {θ : Subst} :
    ∀ {φ : Atom}, AtomHolds w I θ φ → AtomHolds w J θ φ
  | .eq _ _, h => h
  | .rel R _, h => ⟨hIJ R h.1, h.2⟩

/-- Soundness principle: an interpretation closed under all rules contains every stage. -/
theorem stage_subset (P : Program) (w : Word) (M : Interp)
    (hM : ∀ ρ ∈ P.rules, ∀ θ : Subst, IsWSubst P.univ w θ →
      (∀ φ ∈ ρ.body, AtomHolds w M θ φ) → ρ.headArgs.map θ ∈ M ρ.head) :
    ∀ n R, stage P w n R ⊆ M R := by
  intro n
  induction n with
  | zero => intro R t h; exact absurd h (Set.notMem_empty t)
  | succ n ih =>
    intro R t h
    rcases h with h | ⟨ρ, hρ, rfl, θ, hθ, hbody, rfl⟩
    · exact ih R h
    · exact hM ρ hρ θ hθ fun φ hφ => atomHolds_mono ih (hbody φ hφ)

theorem eval_subset (P : Program) (w : Word) (M : Interp)
    (hM : ∀ ρ ∈ P.rules, ∀ θ : Subst, IsWSubst P.univ w θ →
      (∀ φ ∈ ρ.body, AtomHolds w M θ φ) → ρ.headArgs.map θ ∈ M ρ.head) :
    eval P w ⊆ M P.ans := by
  rintro t ⟨n, hn⟩
  exact stage_subset P w M hM n _ hn

theorem atomHolds_E {P : Program} {w : Word} {θ : Subst} {φ : Atom}
    (h : AtomHolds w (E P w) θ φ) : ∃ n, AtomHolds w (stage P w n) θ φ := by
  cases φ with
  | eq x α => exact ⟨0, h⟩
  | rel R args =>
    obtain ⟨⟨n, hn⟩, h2⟩ := h
    exact ⟨n, hn, h2⟩

theorem atomsHold_E {P : Program} {w : Word} {θ : Subst} :
    ∀ {l : List Atom}, (∀ φ ∈ l, AtomHolds w (E P w) θ φ) →
      ∃ n, ∀ φ ∈ l, AtomHolds w (stage P w n) θ φ
  | [], _ => ⟨0, by simp⟩
  | φ :: l, h => by
    obtain ⟨n₁, h₁⟩ := atomHolds_E (h φ (by simp))
    obtain ⟨n₂, h₂⟩ := atomsHold_E (l := l) fun ψ hψ => h ψ (by simp [hψ])
    refine ⟨max n₁ n₂, fun ψ hψ => ?_⟩
    rcases List.mem_cons.mp hψ with rfl | hψ
    · exact atomHolds_mono (stage_mono P w (le_max_left _ _)) h₁
    · exact atomHolds_mono (stage_mono P w (le_max_right _ _)) (h₂ ψ hψ)

/-- Completeness principle: the union of all stages is closed under the rules. -/
theorem E_closed {P : Program} {w : Word} {ρ : Rule} (hρ : ρ ∈ P.rules) {θ : Subst}
    (hθ : IsWSubst P.univ w θ) (hbody : ∀ φ ∈ ρ.body, AtomHolds w (E P w) θ φ) :
    ρ.headArgs.map θ ∈ E P w ρ.head := by
  obtain ⟨n, hn⟩ := atomsHold_E hbody
  exact ⟨n + 1, Or.inr ⟨ρ, hρ, rfl, θ, hθ, hn, rfl⟩⟩

theorem accepts_iff_E (P : Program) (w : Word) : Accepts P w ↔ [] ∈ E P w P.ans := Iff.rfl

end FCProof
