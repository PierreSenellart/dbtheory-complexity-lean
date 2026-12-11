import Problem

/-!
# Pumping with three nonempty factors

For an infinite regular language `L` given by a DFA, there are nonempty words `α, β, γ` with
`α β^N γ ∈ L` for every `N` (footnote 9 of the paper).
-/

namespace Proof

open Problem

/-- `β^N` as a word. -/
def wpow {σ : Type} (β : List σ) (N : ℕ) : List σ := (List.replicate N β).flatten

lemma wpow_succ {σ : Type} (β : List σ) (N : ℕ) : wpow β (N + 1) = β ++ wpow β N := by
  simp [wpow, List.replicate_succ]

lemma evalFrom_wpow {σ τ : Type} (M : DFA σ τ) (q : τ) (β : List σ) (hq : M.evalFrom q β = q) :
    ∀ N, M.evalFrom q (wpow β N) = q
  | 0 => by simp [wpow]
  | N + 1 => by rw [wpow_succ, DFA.evalFrom_of_append, hq, evalFrom_wpow M q β hq N]

theorem exists_pump (P : Param) :
    ∃ α β γ : List (Fin P.k), α ≠ [] ∧ β ≠ [] ∧ γ ≠ [] ∧
      ∀ N, α ++ wpow β N ++ γ ∈ P.L := by
  -- a long word of `L`
  have hlong : ∃ w ∈ P.L, P.n + 2 ≤ w.length := by
    by_contra h
    push Not at h
    apply P.infinite
    apply (List.finite_length_le (Fin P.k) (P.n + 1)).subset
    intro w hw
    have := h w hw
    simp only [Set.mem_ofPred_eq]
    omega
  obtain ⟨w, hwL, hwlen⟩ := hlong
  have hacc := hwL
  rw [← P.dfa_accepts, DFA.mem_accepts] at hacc
  obtain ⟨h, w', rfl⟩ : ∃ h w', w = h :: w' := by
    cases w with
    | nil => simp at hwlen
    | cons h w' => exact ⟨h, w', rfl⟩
  set M : DFA (Fin P.k) (Fin P.n) := ⟨P.δ, P.q₀, (P.F : Set (Fin P.n))⟩ with hM
  have hlen : Fintype.card (Fin P.n) ≤ w'.length := by
    simp only [Fintype.card_fin, List.length_cons] at hwlen ⊢; omega
  obtain ⟨q, a, b, c, hsplit, hab, hb, ha, hbq, hc⟩ :=
    M.evalFrom_split (s := M.step M.start h) (t := M.eval (h :: w')) hlen
      (by simp [DFA.eval, DFA.evalFrom_cons])
  refine ⟨h :: a, b, c, by simp, hb, ?_, fun N => ?_⟩
  · rintro rfl
    have := congrArg List.length hsplit
    simp only [List.length_append, List.length_nil, Fintype.card_fin] at this hab
    simp only [List.length_cons] at hwlen
    omega
  · rw [← P.dfa_accepts, DFA.mem_accepts]
    have : M.eval (h :: a ++ wpow b N ++ c) = M.eval (h :: w') := by
      simp only [DFA.eval, List.cons_append, DFA.evalFrom_cons, DFA.evalFrom_of_append, ha,
        evalFrom_wpow M q b hbq N, hc]
    rw [this]
    exact hacc

end Proof
