import Problem
import Mathlib

/-!
# Words: infixes, infix-free languages, and stable legs (Lemma 5.5 of the paper)
-/

namespace Proof

open Problem

variable {σ : Type}

theorem strictInfix_of_infix {w v : List σ} (h : w <:+: v) (hl : w.length < v.length) :
    IsStrictInfix w v := by
  obtain ⟨s, t, rfl⟩ := h
  refine ⟨s, t, rfl, ?_⟩
  intro hst
  have : s.length + t.length = 0 := by
    have := congrArg List.length hst
    simpa using this
  simp at hl
  omega

/-- In a reduced language, a strictly shorter infix of a word of the language is not in
the language. -/
theorem not_mem_of_infix {L : Set (List σ)} (hL : Reduced L) {w v : List σ} (hv : v ∈ L)
    (h : w <:+: v) (hl : w.length < v.length) : w ∉ L :=
  hL v hv w (strictInfix_of_infix h hl)

/-- In a reduced language, an infix of a word of the language that is in the language is
the word itself. -/
theorem eq_of_infix_mem {L : Set (List σ)} (hL : Reduced L) {w v : List σ} (hv : v ∈ L)
    (hw : w ∈ L) (h : w <:+: v) : w = v := by
  rcases lt_or_eq_of_le h.length_le with hl | hl
  · exact absurd hw (not_mem_of_infix hL hv h hl)
  · exact h.eq_of_length hl

/-- Stable legs: a body `x` and four nonempty legs with `αxβ ∈ L`, `γxδ ∈ L`, and no infix
of `αxδ` in `L`. -/
structure Legs (L : Set (List σ)) where
  x : σ
  α : List σ
  β : List σ
  γ : List σ
  δ : List σ
  hα : α ≠ []
  hβ : β ≠ []
  hγ : γ ≠ []
  hδ : δ ≠ []
  hαβ : α ++ x :: β ∈ L
  hγδ : γ ++ x :: δ ∈ L
  stable : ∀ w ∈ L, ¬ w <:+: α ++ x :: δ

private theorem infix_of_long_prefix {α' δ' P η S : List σ} {x : σ}
    (hPS : P ++ η ++ S = α' ++ x :: δ') (hcon : α'.length ≤ P.length) :
    η <:+: x :: δ' := by
  have h1 : (P ++ η ++ S).drop P.length = η ++ S := by simp
  rw [hPS, List.drop_append, List.drop_eq_nil_of_le hcon] at h1
  simp only [List.nil_append] at h1
  have h2 : η <+: (x :: δ').drop (P.length - α'.length) := by
    rw [h1]; exact List.prefix_append _ _
  exact h2.isInfix.trans (List.drop_suffix _ _).isInfix

private theorem infix_of_long_suffix {α' δ' P η S : List σ} {x : σ}
    (hPS : P ++ η ++ S = α' ++ x :: δ') (hcon : δ'.length ≤ S.length) :
    η <:+: α' ++ [x] := by
  have h1 : (P ++ η ++ S).take (P ++ η).length = P ++ η := List.take_left
  have hl : (P ++ η).length ≤ (α' ++ [x]).length := by
    have := congrArg List.length hPS; simp at this ⊢; omega
  rw [hPS, show α' ++ x :: δ' = (α' ++ [x]) ++ δ' by simp,
    List.take_append_of_le_length hl] at h1
  have h3 : P ++ η <+: α' ++ [x] := by rw [← h1]; exact List.take_prefix _ _
  exact (List.infix_append P η [] |>.trans (by simp)).trans h3.isInfix

private theorem decomp_middle {α' δ' P η S : List σ} {x : σ}
    (hPS : P ++ η ++ S = α' ++ x :: δ') (hP : P.length < α'.length)
    (hS : S.length < δ'.length) :
    η = α'.drop P.length ++ x :: δ'.take (δ'.length - S.length) := by
  have h1 : ((P ++ η ++ S).drop P.length).take η.length = η := by simp
  rw [hPS, List.drop_append_of_le_length (by omega), List.take_append] at h1
  have hlen := congrArg List.length hPS
  simp at hlen
  rw [List.take_of_length_le (by simp; omega)] at h1
  rw [← h1]
  congr 1
  have : η.length - (α'.drop P.length).length = (δ'.length - S.length) + 1 := by
    simp; omega
  rw [this]; simp

/-- Lemma 5.5: a four-legged language has stable legs. -/
theorem exists_legs {L : Set (List σ)} (h : FourLegged L) : Nonempty (Legs L) := by
  classical
  obtain ⟨hL, x, α', β', γ', δ', hα, hβ, hγ, hδ, hαβ, hγδ, hαδ⟩ := h
  by_cases hs : ∃ η ∈ L, η <:+: α' ++ x :: δ'
  swap
  · exact ⟨⟨x, α', β', γ', δ', hα, hβ, hγ, hδ, hαβ, hγδ, fun w hw hi => hs ⟨w, hw, hi⟩⟩⟩
  obtain ⟨η, hηL, P, S, hPS⟩ := hs
  have hlen := congrArg List.length hPS
  simp at hlen
  have hα0 : 0 < α'.length := List.length_pos_of_ne_nil hα
  have hγ0 : 0 < γ'.length := List.length_pos_of_ne_nil hγ
  have hβ0 : 0 < β'.length := List.length_pos_of_ne_nil hβ
  have hδ0 : 0 < δ'.length := List.length_pos_of_ne_nil hδ
  have hP : P.length < α'.length := by
    by_contra hcon
    have hinf := infix_of_long_prefix hPS (not_lt.mp hcon)
    have hinf' : η <:+: γ' ++ x :: δ' := hinf.trans (List.suffix_append _ _).isInfix
    have hl : η.length < (γ' ++ x :: δ').length := by
      have := hinf.length_le; simp at this ⊢; omega
    exact not_mem_of_infix hL hγδ hinf' hl hηL
  have hS : S.length < δ'.length := by
    by_contra hcon
    have hinf := infix_of_long_suffix hPS (not_lt.mp hcon)
    have hinf' : η <:+: α' ++ x :: β' := hinf.trans (by
      rw [show α' ++ x :: β' = (α' ++ [x]) ++ β' by simp]
      exact (List.prefix_append _ _).isInfix)
    have hl : η.length < (α' ++ x :: β').length := by
      have := hinf.length_le; simp at this ⊢; omega
    exact not_mem_of_infix hL hαβ hinf' hl hηL
  have hηdec := decomp_middle hPS hP hS
  set r := δ'.length - S.length with hr
  set α1 := α'.drop P.length with hα1
  set δ1 := δ'.take r with hδ1
  have hα1ne : α1 ≠ [] := by
    intro h; have := congrArg List.length h; simp [hα1] at this; omega
  have hδ1ne : δ1 ≠ [] := by
    intro h; have := congrArg List.length h; simp [hδ1, hr] at this; omega
  have hηL' : α1 ++ x :: δ1 ∈ L := hηdec ▸ hηL
  have hstrict : P ++ S ≠ [] := by
    intro hnil
    simp at hnil
    obtain ⟨rfl, rfl⟩ := hnil
    apply hαδ
    have : η = α' ++ x :: δ' := by simpa using hPS
    exact this ▸ hηL
  by_cases hS0 : S = []
  · have hP0 : P ≠ [] := by simpa [hS0] using hstrict
    have hPl : 0 < P.length := List.length_pos_of_ne_nil hP0
    refine ⟨⟨x, α1, δ1, α', β', hα1ne, hδ1ne, hα, hβ, hηL', hαβ, ?_⟩⟩
    intro w hw hinf
    have hsub : α1 ++ x :: β' <:+: α' ++ x :: β' := by
      have : α' ++ x :: β' = α'.take P.length ++ (α1 ++ x :: β') := by
        rw [← List.append_assoc, hα1, List.take_append_drop]
      rw [this]; exact (List.suffix_append _ _).isInfix
    have hl : w.length < (α' ++ x :: β').length := by
      have h1 := hinf.length_le
      simp [hα1] at h1 ⊢; omega
    exact not_mem_of_infix hL hαβ (hinf.trans hsub) hl hw
  · have hSl : 0 < S.length := List.length_pos_of_ne_nil hS0
    refine ⟨⟨x, γ', δ', α1, δ1, hγ, hδ, hα1ne, hδ1ne, hγδ, hηL', ?_⟩⟩
    intro w hw hinf
    have hsub : γ' ++ x :: δ1 <:+: γ' ++ x :: δ' := by
      have : γ' ++ x :: δ' = (γ' ++ x :: δ1) ++ δ'.drop r := by
        simp [hδ1]
      rw [this]; exact (List.prefix_append _ _).isInfix
    have hl : w.length < (γ' ++ x :: δ').length := by
      have h1 := hinf.length_le
      simp [hδ1] at h1 ⊢; omega
    exact not_mem_of_infix hL hγδ (hinf.trans hsub) hl hw

end Proof
