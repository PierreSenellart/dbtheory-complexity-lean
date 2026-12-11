import Problem

/-!
# Word combinatorics for four-legged languages

Basic facts about infixes in reduced (infix-free) languages, and the "stable legs" lemma
(Definition 5.4 and Lemma 5.5 of the full version, used there in the proof of Theorem 5.3, which
is Theorem 5.5 of the published version): every four-legged language has *stable* legs, i.e. legs
`α, β, γ, δ` with body `x` such that no infix of `αxδ` is in `L`.
-/

namespace Proof

open Problem

variable {σ : Type}

theorem isStrictInfix_of_infix_of_ne {a b : List σ} (h : a <:+: b) (hne : a ≠ b) :
    IsStrictInfix a b := by
  obtain ⟨d, g, rfl⟩ := h
  refine ⟨d, g, rfl, ?_⟩
  intro h0
  rw [List.append_eq_nil_iff] at h0
  apply hne
  simp [h0.1, h0.2]

theorem eq_of_infix_of_mem {L : Set (List σ)} (hL : Reduced L) {a b : List σ} (hb : b ∈ L)
    (ha : a ∈ L) (h : a <:+: b) : a = b := by
  by_contra hne
  exact hL b hb a (isStrictInfix_of_infix_of_ne h hne) ha

/-- A word that is an infix of a word of `L`, and shorter, is not in `L`. -/
theorem not_mem_of_infix_of_length_lt {L : Set (List σ)} (hL : Reduced L) {a b : List σ}
    (hb : b ∈ L) (h : a <:+: b) (hlt : a.length < b.length) : a ∉ L := by
  intro ha
  have := eq_of_infix_of_mem hL hb ha h
  subst this
  omega

/-- Stable legs (Definition 5.4): `αxβ ∈ L`, `γxδ ∈ L`, the legs are non-empty and no infix of
`αxδ` is in `L`. -/
structure StableLegs (L : Set (List σ)) (x : σ) (α β γ δ : List σ) : Prop where
  hα : α ≠ []
  hβ : β ≠ []
  hγ : γ ≠ []
  hδ : δ ≠ []
  hA : α ++ x :: β ∈ L
  hB : γ ++ x :: δ ∈ L
  hS : ∀ w, w <:+: α ++ x :: δ → w ∉ L

/-- **Lemma 5.5 (full version).** A four-legged language has stable legs. The proof follows the
paper's. -/
theorem exists_stableLegs {L : Set (List σ)} (h : FourLegged L) :
    ∃ x α β γ δ, StableLegs L x α β γ δ := by
  obtain ⟨hL, x, α', β', γ', δ', hα', hβ', hγ', hδ', hA, hB, hN⟩ := h
  by_cases hst : ∀ w, w <:+: α' ++ x :: δ' → w ∉ L
  · exact ⟨x, α', β', γ', δ', ⟨hα', hβ', hγ', hδ', hA, hB, hst⟩⟩
  push Not at hst
  obtain ⟨η, ⟨P, S, hPS⟩, hη⟩ := hst
  -- `η` is not an infix of `x δ'`
  have hP : P.length < α'.length := by
    by_contra hle
    push Not at hle
    have h1 : η <:+: x :: δ' := by
      refine ⟨P.drop α'.length, S, ?_⟩
      have := congrArg (List.drop α'.length) hPS
      rw [List.drop_left] at this
      rw [← this, List.append_assoc, List.append_assoc, List.drop_append_of_le_length hle]
    have h2 : η <:+: γ' ++ x :: δ' := h1.trans (List.suffix_append _ _).isInfix
    refine not_mem_of_infix_of_length_lt hL hB h2 ?_ hη
    have := h1.length_le
    have : 0 < γ'.length := List.length_pos_iff.mpr hγ'
    simp only [List.length_append, List.length_cons] at *
    omega
  have hS : S.length < δ'.length := by
    by_contra hle
    push Not at hle
    have hlen := congrArg List.length hPS
    simp only [List.length_append, List.length_cons] at hlen
    have h1 : η <:+: α' ++ [x] := by
      have hPS2 : (P ++ η) ++ S = (α' ++ [x]) ++ δ' := by simpa using hPS
      rcases List.append_eq_append_iff.mp hPS2 with ⟨a', h3, _⟩ | ⟨c', h3, h4⟩
      · exact ⟨P, a', h3.symm⟩
      · have := congrArg List.length h4
        simp only [List.length_append] at this
        have hc' : c' = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hc'
        exact ⟨P, [], by simpa using h3⟩
    have h2 : η <:+: α' ++ x :: β' := h1.trans
      (by rw [show α' ++ x :: β' = (α' ++ [x]) ++ β' by simp]; exact (List.prefix_append _ _).isInfix)
    refine not_mem_of_infix_of_length_lt hL hA h2 ?_ hη
    have := h1.length_le
    have : 0 < β'.length := List.length_pos_iff.mpr hβ'
    simp only [List.length_append, List.length_cons] at *
    omega
  -- decompose `α' = P α₁`, `δ' = δ₁ S`, `η = α₁ x δ₁`
  have hPS' : α' ++ x :: δ' = P ++ (η ++ S) := by rw [← hPS, List.append_assoc]
  rcases List.append_eq_append_iff.mp hPS' with ⟨a', hP', _⟩ | ⟨α₁, hα, hηS⟩
  · have := congrArg List.length hP'
    simp only [List.length_append] at this
    omega
  rcases List.append_eq_append_iff.mp hηS with ⟨a', _, hS'⟩ | ⟨c', hη', hxδ⟩
  · have := congrArg List.length hS'
    simp only [List.length_append, List.length_cons] at this
    omega
  obtain _ | ⟨y, δ₁⟩ := c'
  · simp only [List.nil_append] at hxδ
    have := congrArg List.length hxδ
    simp only [List.length_cons] at this
    omega
  simp only [List.cons_append, List.cons.injEq] at hxδ
  obtain ⟨rfl, hδ⟩ := hxδ
  have hα₁ : α₁ ≠ [] := by
    rintro rfl
    simp at hα
    subst hα
    omega
  have hδ₁ : δ₁ ≠ [] := by
    rintro rfl
    simp at hδ
    subst hδ
    omega
  subst hα hδ
  have hη₁ : η = α₁ ++ x :: δ₁ := by simpa using hη'
  subst hη₁
  by_cases hSe : S = []
  · -- then `P ≠ []`
    subst hSe
    have hPe : P ≠ [] := by
      rintro rfl
      apply hN
      simpa using hη
    refine ⟨x, α₁, δ₁, P ++ α₁, β', ⟨hα₁, hδ₁, by simp [hα₁], hβ', hη, hA, ?_⟩⟩
    intro w hw
    refine not_mem_of_infix_of_length_lt hL hA
      (hw.trans (by rw [List.append_assoc]; exact (List.suffix_append _ _).isInfix)) ?_
    have := hw.length_le
    have : 0 < P.length := List.length_pos_iff.mpr hPe
    simp only [List.length_append, List.length_cons] at *
    omega
  · refine ⟨x, γ', δ₁ ++ S, α₁, δ₁, ⟨hγ', by simp [hδ₁], hα₁, hδ₁, hB, hη, ?_⟩⟩
    intro w hw
    refine not_mem_of_infix_of_length_lt hL hB
      (hw.trans ?_) ?_
    · rw [show γ' ++ x :: (δ₁ ++ S) = (γ' ++ x :: δ₁) ++ S by simp]
      exact (List.prefix_append _ _).isInfix
    · have := hw.length_le
      have : 0 < S.length := List.length_pos_iff.mpr hSe
      simp only [List.length_append, List.length_cons] at *
      omega

end Proof
