import Proof.Lang

/-!
# Gadget data

From a language `L` with a neutral letter such that `reduce L` is not local, we extract the words
used to build the hardness gadgets of the reduction: a letter `c` (the label of the "vertex facts")
and five non-empty words `γ, δ, α, β, μ` satisfying the conditions below.
-/

namespace Proof

open Problem

/-- The words used by the reduction. -/
structure GadgetData {n : ℕ} (L : Set (List (Fin n))) where
  c : Fin n
  γ : List (Fin n)
  δ : List (Fin n)
  α : List (Fin n)
  β : List (Fin n)
  μ : List (Fin n)
  hγ : γ ≠ []
  hδ : δ ≠ []
  hα : α ≠ []
  hβ : β ≠ []
  hμ : 2 ≤ μ.length
  hY : γ ++ [c] ++ μ ++ [c] ++ δ ∈ L
  hX : α ++ [c] ++ μ ++ [c] ++ β ∈ L
  hZ : ∀ τ, (τ <:+: γ ∨ τ <:+: δ ∨ τ <:+: α ∨ τ <:+: β ∨ τ <:+: μ) → τ ∉ L
  hO : ∀ s r, s <:+ γ → r <+: μ → s ++ [c] ++ r ∉ L
  hA : ∀ s r, (s <:+ μ ∨ s <:+ α) → (r <+: δ ∨ r <+: μ) → s ++ [c] ++ r ∉ L
  hB : ∀ s r, s <:+ μ → (r <+: β ∨ r <+: δ) → s ++ [c] ++ r ∉ L

section

variable {σ : Type} [DecidableEq σ]

theorem er_eq_nil_of_sub {e : σ} {s l : List σ} (hs : s ⊆ l) (hl : ∀ a ∈ l, a = e) :
    er e s = [] :=
  er_eq_nil_of_all fun a ha => hl a (hs ha)

end

theorem nil_not_mem (P : Param) : [] ∉ P.L := by
  intro h
  apply P.notLocal
  apply isLocal_of_letterCartesian
  intro x α β γ δ h1 _
  exfalso
  refine reduce_infix_free h1 h (List.nil_infix) ?_
  simp

theorem not_letterCartesian (P : Param) : ¬ LetterCartesian (reduce P.L) :=
  fun h => P.notLocal (isLocal_of_letterCartesian _ h)

/-- The gadget data exists. -/
theorem gadgetData_nonempty (P : Param) : Nonempty (GadgetData P.L) := by
  obtain ⟨e, he⟩ := P.hasNeutral
  have hε := nil_not_mem P
  have hLC := not_letterCartesian P
  have : ∃ (x : Fin P.n) (α β γ δ : List (Fin P.n)), α ++ [x] ++ β ∈ reduce P.L ∧
      γ ++ [x] ++ δ ∈ reduce P.L ∧ α ++ [x] ++ δ ∉ reduce P.L := by
    by_contra hc
    apply hLC
    intro x α β γ δ h1 h2
    by_contra h3
    exact hc ⟨x, α, β, γ, δ, h1, h2, h3⟩
  obtain ⟨x, α', β', γ', δ', h1, h2, h3⟩ := this
  have hee : ∀ a ∈ [e, e], a = e := by simp
  have he1 : ∀ a ∈ [e], a = e := by simp
  rcases lemma59 he x α' β' γ' δ' h1 h2 h3 with ⟨y, hy⟩ | ⟨α, β, γ, δ, ha, hb, hc, hd, k1, k2, k3⟩
  · -- the case `yy ∈ reduce L`
    have hye : y ≠ e := by
      rintro rfl
      apply hε
      have := hy.1
      rwa [mem_congr_er he (w' := []) (by simp)] at this
    have hy1 : [y] ∉ P.L := fun h =>
      reduce_infix_free hy h ⟨[], [y], by simp⟩ (by simp)
    have key : ∀ s r : List (Fin P.n), er e s = [] → er e r = [] → s ++ [y] ++ r ∉ P.L := by
      intro s r hs hr hin
      apply hy1
      rwa [mem_congr_er he (w' := [y]) (by simp [hs, hr, er_cons_of_ne hye])] at hin
    refine ⟨⟨y, [e], [e], [e], [e], [e, e], by simp, by simp, by simp, by simp, by simp,
      ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [mem_congr_er he (w' := [y, y]) (by simp [er_cons_of_ne hye])]
      exact hy.1
    · rw [mem_congr_er he (w' := [y, y]) (by simp [er_cons_of_ne hye])]
      exact hy.1
    · intro τ hτ hin
      apply hε
      have hτe : er e τ = [] := by
        rcases hτ with h | h | h | h | h <;>
          first
          | exact er_eq_nil_of_sub h.subset he1
          | exact er_eq_nil_of_sub h.subset hee
      rwa [mem_congr_er he (w' := []) (by simp [hτe])] at hin
    · intro s r hs hr
      exact key s r (er_eq_nil_of_sub hs.subset he1) (er_eq_nil_of_sub hr.subset hee)
    · intro s r hs hr
      refine key s r ?_ ?_
      · rcases hs with h | h
        · exact er_eq_nil_of_sub h.subset hee
        · exact er_eq_nil_of_sub h.subset he1
      · rcases hr with h | h
        · exact er_eq_nil_of_sub h.subset he1
        · exact er_eq_nil_of_sub h.subset hee
    · intro s r hs hr
      refine key s r (er_eq_nil_of_sub hs.subset hee) ?_
      rcases hr with h | h
      · exact er_eq_nil_of_sub h.subset he1
      · exact er_eq_nil_of_sub h.subset he1
  · -- the four-legged case, with body `e`
    obtain ⟨α, β, γ, δ, ha, hb, hc, hd, k1, k2, k3⟩ := lemma55 e α β γ δ ha hb hc hd k1 k2 k3
    -- membership is invariant under adding `e`s
    have drop_r : ∀ s r : List (Fin P.n), er e r = [] → (s ++ [e] ++ r ∈ P.L ↔ s ∈ P.L) := by
      intro s r hr
      exact mem_congr_er he (by simp [hr])
    have drop_s : ∀ s r : List (Fin P.n), er e s = [] → (s ++ [e] ++ r ∈ P.L ↔ r ∈ P.L) := by
      intro s r hs
      exact mem_congr_er he (by simp [hs])
    refine ⟨⟨e, γ, δ, α, β, [e, e], hc, hd, ha, hb, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [mem_congr_er he (w' := γ ++ [e] ++ δ) (by simp)]
      exact k2.1
    · rw [mem_congr_er he (w' := α ++ [e] ++ β) (by simp)]
      exact k1.1
    · intro τ hτ hin
      rcases hτ with h | h | h | h | h
      · exact reduce_infix_free k2 hin (strict_of_infix_left h).1 (strict_of_infix_left h).2
      · exact reduce_infix_free k2 hin (strict_of_infix_right h).1 (strict_of_infix_right h).2
      · exact reduce_infix_free k1 hin (strict_of_infix_left h).1 (strict_of_infix_left h).2
      · exact reduce_infix_free k1 hin (strict_of_infix_right h).1 (strict_of_infix_right h).2
      · apply hε
        rwa [mem_congr_er he (w' := []) (by simp [er_eq_nil_of_sub h.subset hee])] at hin
    · intro s r hs hr hin
      rw [drop_r s r (er_eq_nil_of_sub hr.subset hee)] at hin
      exact reduce_infix_free k2 hin (strict_of_suffix hs).1 (strict_of_suffix hs).2
    · intro s r hs hr hin
      rcases hs with hs | hs
      · rw [drop_s s r (er_eq_nil_of_sub hs.subset hee)] at hin
        rcases hr with hr | hr
        · exact reduce_infix_free k2 hin (strict_of_prefix hr).1 (strict_of_prefix hr).2
        · apply hε
          rwa [mem_congr_er he (w' := []) (by simp [er_eq_nil_of_sub hr.subset hee])] at hin
      · rcases hr with hr | hr
        · exact k3 _ (infix_mid_of hs hr) hin
        · rw [drop_r s r (er_eq_nil_of_sub hr.subset hee)] at hin
          exact reduce_infix_free k1 hin (strict_of_suffix hs).1 (strict_of_suffix hs).2
    · intro s r hs hr hin
      rw [drop_s s r (er_eq_nil_of_sub hs.subset hee)] at hin
      rcases hr with hr | hr
      · exact reduce_infix_free k1 hin (strict_of_prefix hr).1 (strict_of_prefix hr).2
      · exact reduce_infix_free k2 hin (strict_of_prefix hr).1 (strict_of_prefix hr).2

end Proof
