import Problem

/-!
# Language-theoretic part of the proof of Proposition 5.7 (hardness)

We follow Section 5.2 of the full version of the paper:

* `Proof.isLocal_of_letterCartesian`: letter-Cartesian languages are local (Claim 3.9 /
  Claim 3.12, through the local overapproximation of Definition 3.10);
* `Proof.claim510`: Claim 5.10 (inserting the neutral letter keeps a word in `reduce(L)`);
* `Proof.lemma59`: Lemma 5.9 (four-legged with body `e`, or a word `xx` in `reduce(L)`);
* `Proof.lemma55`: Lemma 5.5 (stable legs);
* `Proof.witness`: the combination used by the reductions.
-/

namespace Proof

open Problem

section Infix

variable {σ : Type}

/-- A word is *safe* for `L` if none of its infixes is in `L`. -/
def Safe (L : Set (List σ)) (w : List σ) : Prop := ∀ τ, τ <:+: w → τ ∉ L

theorem Safe.mono {L : Set (List σ)} {w w' : List σ} (h : Safe L w') (hw : w <:+: w') :
    Safe L w :=
  fun τ hτ => h τ (hτ.trans hw)

theorem Safe.not_mem {L : Set (List σ)} {w : List σ} (h : Safe L w) : w ∉ L :=
  h w (List.infix_refl w)

theorem isStrictInfix_iff {τ β : List σ} :
    IsStrictInfix τ β ↔ τ <:+: β ∧ τ.length < β.length := by
  constructor
  · rintro ⟨δ, γ, rfl, h⟩
    refine ⟨⟨δ, γ, rfl⟩, ?_⟩
    simp only [List.length_append]
    rcases δ with _ | ⟨d, δ⟩
    · rcases γ with _ | ⟨c, γ⟩
      · exact absurd rfl h
      · simp
    · simp; omega
  · rintro ⟨⟨δ, γ, rfl⟩, hl⟩
    refine ⟨δ, γ, rfl, ?_⟩
    intro h
    rw [List.append_eq_nil_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hl

theorem reduce_mem {L : Set (List σ)} {α : List σ} (h : α ∈ reduce L) : α ∈ L := h.1

theorem reduce_strict {L : Set (List σ)} {α τ : List σ} (h : α ∈ reduce L) (hτ : τ <:+: α)
    (hl : τ.length < α.length) : τ ∉ L :=
  fun hτL => h.2 ⟨τ, hτL, isStrictInfix_iff.mpr ⟨hτ, hl⟩⟩

theorem reduce_eq_of_infix {L : Set (List σ)} {α τ : List σ} (h : α ∈ reduce L)
    (hτ : τ <:+: α) (hτL : τ ∈ L) : τ = α := by
  by_contra hne
  have hle := hτ.length_le
  have hlt : τ.length < α.length := by
    rcases Nat.lt_or_eq_of_le hle with h' | h'
    · exact h'
    · exact absurd (List.IsInfix.eq_of_length hτ h') hne
  exact reduce_strict h hτ hlt hτL

theorem mem_reduce_of {L : Set (List σ)} {α : List σ} (hα : α ∈ L)
    (h : ∀ τ, τ <:+: α → τ.length < α.length → τ ∉ L) : α ∈ reduce L :=
  ⟨hα, fun ⟨τ, hτL, hs⟩ => h τ (isStrictInfix_iff.mp hs).1 (isStrictInfix_iff.mp hs).2 hτL⟩

/-- Every word with an infix in `L` has an infix in `reduce(L)`. -/
theorem exists_reduce_infix {L : Set (List σ)} {w τ₀ : List σ} (h : τ₀ <:+: w) (hL : τ₀ ∈ L) :
    ∃ η, η <:+: w ∧ η ∈ reduce L := by
  classical
  have hex : ∃ k, ∃ τ, τ <:+: w ∧ τ ∈ L ∧ τ.length = k := ⟨_, τ₀, h, hL, rfl⟩
  obtain ⟨η, hη, hηL, hηk⟩ := Nat.find_spec hex
  refine ⟨η, hη, mem_reduce_of hηL fun τ hτ hlt hτL => ?_⟩
  have := Nat.find_min hex (hηk ▸ hlt)
  exact this ⟨τ, hτ.trans hη, hτL, rfl⟩

/-- Infixes of `u ++ x :: v`. -/
theorem infix_append_cons {τ u v : List σ} {x : σ} (h : τ <:+: u ++ x :: v) :
    τ <:+: u ∨ τ <:+: v ∨ ∃ u₂ v₁, u₂ <:+ u ∧ v₁ <+: v ∧ τ = u₂ ++ x :: v₁ := by
  obtain ⟨s, t, hst⟩ := h
  rw [List.append_assoc] at hst
  rcases List.append_eq_append_iff.mp hst with ⟨a, hu, ht⟩ | ⟨c, hs, hc⟩
  · -- u = s ++ a, τ ++ t = a ++ x :: v
    rcases List.append_eq_append_iff.mp ht with ⟨b, ha, hxv⟩ | ⟨d, hτ, ht'⟩
    · -- a = τ ++ b
      left
      exact ⟨s, b, by rw [hu, ha, List.append_assoc]⟩
    · -- τ = a ++ d, x :: v = d ++ t
      rcases d with _ | ⟨y, d⟩
      · left
        simp only [List.append_nil] at hτ
        exact ⟨s, [], by rw [hu, hτ, List.append_nil]⟩
      · simp only [List.cons_append, List.cons.injEq] at ht'
        obtain ⟨rfl, rfl⟩ := ht'
        right; right
        exact ⟨a, d, ⟨s, hu.symm⟩, ⟨t, rfl⟩, hτ⟩
  · -- s = u ++ c, x :: v = c ++ (τ ++ t)
    rcases c with _ | ⟨y, c⟩
    · simp only [List.nil_append] at hc
      rcases τ with _ | ⟨z, τ⟩
      · left; exact ⟨[], u, by simp⟩
      · simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        right; right
        exact ⟨[], τ, List.nil_suffix, ⟨t, rfl⟩, rfl⟩
    · simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      right; left
      exact ⟨c, t, by simp⟩

/-- Infixes of `u ++ v`. -/
theorem infix_append_split {τ u v : List σ} (h : τ <:+: u ++ v) :
    τ <:+: u ∨ τ <:+: v ∨ ∃ u₂ v₁, u₂ <:+ u ∧ v₁ <+: v ∧ τ = u₂ ++ v₁ := by
  obtain ⟨s, t, hst⟩ := h
  rw [List.append_assoc] at hst
  rcases List.append_eq_append_iff.mp hst with ⟨a, hu, ht⟩ | ⟨c, hs, hc⟩
  · rcases List.append_eq_append_iff.mp ht with ⟨b, ha, hxv⟩ | ⟨d, hτ, ht'⟩
    · left
      exact ⟨s, b, by rw [hu, ha, List.append_assoc]⟩
    · right; right
      exact ⟨a, d, ⟨s, hu.symm⟩, ⟨t, ht'.symm⟩, hτ⟩
  · right; left
    exact ⟨c, t, by rw [hc, List.append_assoc]⟩

theorem suffix_prefix_infix {u v u₂ v₁ : List σ} (hu : u₂ <:+ u) (hv : v₁ <+: v) (x : σ) :
    u₂ ++ x :: v₁ <:+: u ++ x :: v := by
  obtain ⟨u₁, rfl⟩ := hu
  obtain ⟨v₂, rfl⟩ := hv
  exact ⟨u₁, v₂, by simp⟩

theorem suffix_prefix_infix' {u v u₂ v₁ : List σ} (hu : u₂ <:+ u) (hv : v₁ <+: v) :
    u₂ ++ v₁ <:+: u ++ v := by
  obtain ⟨u₁, rfl⟩ := hu
  obtain ⟨v₂, rfl⟩ := hv
  exact ⟨u₁, v₂, by simp⟩

end Infix

section Neutral

variable {σ : Type} {L : Set (List σ)} {e : σ}

theorem neutral_iff (hn : IsNeutral L e) (u v : List σ) : u ++ v ∈ L ↔ u ++ e :: v ∈ L := by
  have := hn u v
  simpa using this

/-- Inserting the neutral letter preserves safety. -/
theorem safe_insert (hn : IsNeutral L e) {u v : List σ} (h : Safe L (u ++ v)) :
    Safe L (u ++ e :: v) := by
  intro τ hτ hτL
  rcases infix_append_cons hτ with h1 | h1 | ⟨u₂, v₁, hu, hv, rfl⟩
  · exact h τ (h1.trans (List.infix_append_left)) hτL
  · exact h τ (h1.trans (List.suffix_append u v).isInfix) hτL
  · exact h (u₂ ++ v₁) (suffix_prefix_infix' hu hv) ((neutral_iff hn _ _).mpr hτL)

/-- Claim 5.10. -/
theorem claim510 (hn : IsNeutral L e) {θ η : List σ} (hθ : θ ≠ []) (hη : η ≠ [])
    (h : θ ++ η ∈ reduce L) : θ ++ e :: η ∈ reduce L := by
  refine mem_reduce_of ((neutral_iff hn _ _).mp h.1) fun τ hτ hlt hτL => ?_
  have hθl : 0 < θ.length := List.length_pos_iff.mpr hθ
  have hηl : 0 < η.length := List.length_pos_iff.mpr hη
  rcases infix_append_cons hτ with h1 | h1 | ⟨u₂, v₁, hu, hv, rfl⟩
  · refine reduce_strict h (h1.trans List.infix_append_left) ?_ hτL
    have := h1.length_le; simp; omega
  · refine reduce_strict h (h1.trans (List.suffix_append θ η).isInfix) ?_ hτL
    have := h1.length_le; simp; omega
  · refine reduce_strict h (suffix_prefix_infix' hu hv) ?_ ((neutral_iff hn _ _).mpr hτL)
    simp at hlt ⊢; omega

/-- Deleting the neutral letter preserves membership in `reduce(L)`. -/
theorem reduce_delete (hn : IsNeutral L e) {u v : List σ} (h : u ++ e :: v ∈ reduce L) :
    u ++ v ∈ reduce L := by
  refine mem_reduce_of ((neutral_iff hn _ _).mpr h.1) fun τ hτ hlt hτL => ?_
  rcases infix_append_split hτ with h1 | h1 | ⟨u₂, v₁, hu, hv, rfl⟩
  · refine reduce_strict h (h1.trans List.infix_append_left) ?_ hτL
    have := h1.length_le; simp at hlt ⊢; omega
  · refine reduce_strict h (h1.trans ((List.suffix_cons e v).trans
      (List.suffix_append u (e :: v))).isInfix) ?_ hτL
    have := h1.length_le; simp at hlt ⊢; omega
  · refine reduce_strict h (suffix_prefix_infix hu hv e) ?_ ((neutral_iff hn _ _).mp hτL)
    simp at hlt ⊢; omega

end Neutral

section Local

variable {n : ℕ}

/-- Definition 3.5: letter-Cartesian languages. -/
def LetterCartesian {σ : Type} (L : Set (List σ)) : Prop :=
  ∀ (x : σ) (α β γ δ : List σ), α ++ x :: β ∈ L → γ ++ x :: δ ∈ L → α ++ x :: δ ∈ L

open Classical in
/-- The transition function of the local overapproximation (Definition 3.10): state `0` is
initial, state `a.succ` is the state reached after reading the letter `a`. -/
noncomputable def ovDelta (L : Set (List (Fin n))) (s : Fin (n + 1)) (b : Fin n) :
    Option (Fin (n + 1)) :=
  if (s = 0 ∧ ∃ τ, b :: τ ∈ L) ∨ (∃ a : Fin n, s = a.succ ∧ ∃ ρ τ, ρ ++ a :: b :: τ ∈ L) then
    some b.succ else none

open Classical in
/-- The final states of the local overapproximation. -/
noncomputable def ovFinal (L : Set (List (Fin n))) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun s => (s = 0 ∧ [] ∈ L) ∨ ∃ a : Fin n, s = a.succ ∧ ∃ ρ, ρ ++ [a] ∈ L

theorem ovDelta_succ {L : Set (List (Fin n))} {a b : Fin n} {t : Fin (n + 1)}
    (h : ovDelta L a.succ b = some t) : t = b.succ ∧ ∃ ρ τ, ρ ++ a :: b :: τ ∈ L := by
  unfold ovDelta at h
  split_ifs at h with hc
  · obtain ⟨rfl⟩ := h
    refine ⟨rfl, ?_⟩
    rcases hc with ⟨h0, -⟩ | ⟨a', ha', hρ⟩
    · exact absurd h0 (Fin.succ_ne_zero a)
    · rw [Fin.succ_inj.mp ha']; exact hρ

theorem ovFinal_succ {L : Set (List (Fin n))} {a : Fin n} (h : a.succ ∈ ovFinal L) :
    ∃ ρ, ρ ++ [a] ∈ L := by
  unfold ovFinal at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  rcases h with ⟨h0, -⟩ | ⟨a', ha', hρ⟩
  · exact absurd h0 (Fin.succ_ne_zero a)
  · rw [Fin.succ_inj.mp ha']; exact hρ

/-- Soundness of the overapproximation on letter-Cartesian languages (Claim 3.12, the
induction). -/
theorem ov_sound {L : Set (List (Fin n))} (hlc : LetterCartesian L) :
    ∀ (β u σ' : List (Fin n)) (a : Fin n) (f : Fin (n + 1)), u ++ a :: σ' ∈ L →
      dfaRun (ovDelta L) a.succ β = some f → f ∈ ovFinal L → u ++ a :: β ∈ L
  | [], u, σ', a, f, hu, hrun, hf => by
    simp only [dfaRun, Option.some.injEq] at hrun
    subst hrun
    obtain ⟨ρ, hρ⟩ := ovFinal_succ hf
    exact hlc a u σ' ρ [] hu hρ
  | b :: β, u, σ', a, f, hu, hrun, hf => by
    simp only [dfaRun] at hrun
    cases hd : ovDelta L a.succ b with
    | none => rw [hd] at hrun; simp at hrun
    | some t =>
      rw [hd] at hrun
      obtain ⟨rfl, ρ, τ, hρ⟩ := ovDelta_succ hd
      have h1 : u ++ a :: b :: τ ∈ L := hlc a u σ' ρ (b :: τ) hu hρ
      have h2 := ov_sound hlc β (u ++ [a]) τ b f (by simpa using h1) hrun hf
      simpa using h2

/-- Completeness of the overapproximation. -/
theorem ov_complete {L : Set (List (Fin n))} :
    ∀ (β ρ : List (Fin n)) (a : Fin n), ρ ++ a :: β ∈ L →
      ∃ f ∈ ovFinal L, dfaRun (ovDelta L) a.succ β = some f
  | [], ρ, a, h => by
    refine ⟨a.succ, ?_, rfl⟩
    unfold ovFinal
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨a, rfl, ρ, h⟩
  | b :: β, ρ, a, h => by
    have hd : ovDelta L a.succ b = some b.succ := by
      unfold ovDelta
      rw [if_pos (Or.inr ⟨a, rfl, ρ, β, h⟩)]
    obtain ⟨f, hf, hrun⟩ := ov_complete β (ρ ++ [a]) b (by simpa using h)
    exact ⟨f, hf, by simp only [dfaRun, hd, Option.bind_some]; exact hrun⟩

open Classical in
/-- Claim 3.9: letter-Cartesian languages are local. -/
theorem isLocal_of_letterCartesian {L : Set (List (Fin n))} (hlc : LetterCartesian L) :
    IsLocal L := by
  refine ⟨n + 1, 0, ovFinal L, ovDelta L, ?_, ?_⟩
  · intro s s' a t t' h h'
    unfold ovDelta at h h'
    split_ifs at h h'
    obtain ⟨rfl⟩ := h
    obtain ⟨rfl⟩ := h'
    rfl
  · intro α
    constructor
    · intro hα
      rcases α with _ | ⟨b, β⟩
      · refine ⟨0, ?_, rfl⟩
        unfold ovFinal
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, hα⟩⟩
      · have hd : ovDelta L 0 b = some b.succ := by
          unfold ovDelta
          rw [if_pos (Or.inl ⟨rfl, β, hα⟩)]
        obtain ⟨f, hf, hrun⟩ := ov_complete β [] b (by simpa using hα)
        exact ⟨f, hf, by simp only [dfaRun, hd, Option.bind_some]; exact hrun⟩
    · rintro ⟨f, hf, hrun⟩
      rcases α with _ | ⟨b, β⟩
      · simp only [dfaRun, Option.some.injEq] at hrun
        subst hrun
        unfold ovFinal at hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨-, h⟩ | ⟨a, ha, -⟩
        · exact h
        · exact absurd ha.symm (Fin.succ_ne_zero a)
      · simp only [dfaRun] at hrun
        cases hd : ovDelta L 0 b with
        | none => rw [hd] at hrun; simp at hrun
        | some t =>
          rw [hd] at hrun
          unfold ovDelta at hd
          split_ifs at hd with hc
          obtain ⟨rfl⟩ := hd
          rcases hc with ⟨-, τ, hτ⟩ | ⟨a, ha, -⟩
          · simpa using ov_sound hlc β [] τ b f (by simpa using hτ) hrun hf
          · exact absurd ha.symm (Fin.succ_ne_zero a)

end Local

section Legs

variable {σ : Type} {L : Set (List σ)} {e : σ}

/-- `reduce(L)` is four-legged (Definition 5.1) with body `e` and legs `α, β, γ, δ`. -/
def FourLeggedE (L : Set (List σ)) (e : σ) (α β γ δ : List σ) : Prop :=
  α ≠ [] ∧ β ≠ [] ∧ γ ≠ [] ∧ δ ≠ [] ∧ α ++ e :: β ∈ reduce L ∧ γ ++ e :: δ ∈ reduce L ∧
    α ++ e :: δ ∉ reduce L

/-- Stable legs with body `e` (Definition 5.4). -/
def StableE (L : Set (List σ)) (e : σ) (α β γ δ : List σ) : Prop :=
  α ≠ [] ∧ β ≠ [] ∧ γ ≠ [] ∧ δ ≠ [] ∧ α ++ e :: β ∈ reduce L ∧ γ ++ e :: δ ∈ reduce L ∧
    Safe L (α ++ e :: δ)

/-- Lemma 5.5: four-legged languages have stable legs (with the same body). -/
theorem lemma55 {α β γ δ : List σ} (h : FourLeggedE L e α β γ δ) :
    ∃ α β γ δ, StableE L e α β γ δ := by
  obtain ⟨hα, hβ, hγ, hδ, h1, h2, h3⟩ := h
  by_cases hs : Safe L (α ++ e :: δ)
  · exact ⟨α, β, γ, δ, hα, hβ, hγ, hδ, h1, h2, hs⟩
  unfold Safe at hs
  push Not at hs
  obtain ⟨τ, hτ, hτL⟩ := hs
  obtain ⟨η, hη, hηR⟩ := exists_reduce_infix hτ hτL
  have hβl : 0 < β.length := List.length_pos_iff.mpr hβ
  have hγl : 0 < γ.length := List.length_pos_iff.mpr hγ
  rcases infix_append_cons hη with h4 | h4 | ⟨α₂, δ₁, hα₂, hδ₁, rfl⟩
  · exfalso
    refine reduce_strict h1 (h4.trans List.infix_append_left) ?_ hηR.1
    have := h4.length_le; simp; omega
  · exfalso
    refine reduce_strict h2 (h4.trans ((List.suffix_cons e δ).trans
      (List.suffix_append γ (e :: δ))).isInfix) ?_ hηR.1
    have := h4.length_le; simp; omega
  · have hα₂ne : α₂ ≠ [] := by
      rintro rfl
      refine reduce_strict h2 ?_ ?_ hηR.1
      · exact suffix_prefix_infix List.nil_suffix hδ₁ e
      · have := hδ₁.length_le; simp; omega
    have hδ₁ne : δ₁ ≠ [] := by
      rintro rfl
      refine reduce_strict h1 ?_ ?_ hηR.1
      · exact suffix_prefix_infix hα₂ List.nil_prefix e
      · have := hα₂.length_le; simp; omega
    obtain ⟨α₁, rfl⟩ := hα₂
    obtain ⟨δ₂, rfl⟩ := hδ₁
    by_cases hδ₂ : δ₂ = []
    · subst hδ₂
      have hα₁ : α₁ ≠ [] := by
        rintro rfl
        exact h3 (by simpa using hηR)
      have hα₁l : 0 < α₁.length := List.length_pos_iff.mpr hα₁
      refine ⟨α₂, δ₁, α₁ ++ α₂, β, hα₂ne, hδ₁ne, hα, hβ, hηR, h1, ?_⟩
      intro τ' hτ' hτ'L
      refine reduce_strict h1 (hτ'.trans ⟨α₁, [], by simp⟩) ?_ hτ'L
      have := hτ'.length_le; simp at this ⊢; omega
    · have hδ₂l : 0 < δ₂.length := List.length_pos_iff.mpr hδ₂
      refine ⟨γ, δ₁ ++ δ₂, α₂, δ₁, hγ, hδ, hα₂ne, hδ₁ne, h2, hηR, ?_⟩
      intro τ' hτ' hτ'L
      refine reduce_strict h2 (hτ'.trans ⟨[], δ₂, by simp⟩) ?_ hτ'L
      have := hτ'.length_le; simp at this ⊢; omega

/-- Lemma 5.9: if `e` is neutral for `L` and `reduce(L)` is not letter-Cartesian, then
`reduce(L)` is four-legged with body `e`, or contains a word `xx`. -/
theorem lemma59 (hn : IsNeutral L e) (hlc : ¬ LetterCartesian (reduce L)) :
    (∃ x, [x, x] ∈ reduce L) ∨ ∃ α β γ δ, FourLeggedE L e α β γ δ := by
  unfold LetterCartesian at hlc
  push Not at hlc
  obtain ⟨x, α, β, γ, δ, h1, h2, h3⟩ := hlc
  have star1 : ¬ (α = [] ∧ β = []) := by
    rintro ⟨rfl, rfl⟩
    have := reduce_eq_of_infix h2 (show [x] <:+: γ ++ x :: δ from ⟨γ, δ, by simp⟩) h1.1
    have hl := congrArg List.length this
    simp at hl
    obtain rfl := List.length_eq_zero_iff.mp (by omega : δ.length = 0)
    exact h3 (by simpa using h1)
  have star2 : ¬ (γ = [] ∧ δ = []) := by
    rintro ⟨rfl, rfl⟩
    have := reduce_eq_of_infix h1 (show [x] <:+: α ++ x :: β from ⟨α, β, by simp⟩) h2.1
    have hl := congrArg List.length this
    simp at hl
    rw [List.length_eq_zero_iff.mp (by omega : α.length = 0)] at h3
    exact h3 (by simpa using h2)
  by_cases hαγ : α ≠ [] ∧ γ ≠ []
  · right
    refine ⟨α, x :: β, γ, x :: δ, hαγ.1, by simp, hαγ.2, by simp,
      claim510 hn hαγ.1 (by simp) h1, claim510 hn hαγ.2 (by simp) h2,
      fun h => h3 (reduce_delete hn h)⟩
  by_cases hβδ : β ≠ [] ∧ δ ≠ []
  · right
    refine ⟨α ++ [x], β, γ ++ [x], δ, by simp, hβδ.1, by simp, hβδ.2, ?_, ?_, ?_⟩
    · have := claim510 hn (θ := α ++ [x]) (η := β) (by simp) hβδ.1 (by simpa using h1)
      simpa using this
    · have := claim510 hn (θ := γ ++ [x]) (η := δ) (by simp) hβδ.2 (by simpa using h2)
      simpa using this
    · intro h
      apply h3
      have := reduce_delete hn h
      simpa using this
  have hcase : (α = [] ∧ δ = []) ∨ (β = [] ∧ γ = []) := by
    by_cases ha : α = []
    · by_cases hd : δ = []
      · exact Or.inl ⟨ha, hd⟩
      · exfalso
        have hb : β = [] := by
          by_contra hb
          exact hβδ ⟨hb, hd⟩
        exact star1 ⟨ha, hb⟩
    · have hc : γ = [] := by
        by_contra hc
        exact hαγ ⟨ha, hc⟩
      by_cases hb : β = []
      · exact Or.inr ⟨hb, hc⟩
      · exfalso
        have hd : δ = [] := by
          by_contra hd
          exact hβδ ⟨hb, hd⟩
        exact star2 ⟨hc, hd⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hβ : β ≠ [] := fun h => star1 ⟨rfl, h⟩
    have hγ : γ ≠ [] := fun h => star2 ⟨h, rfl⟩
    have hA : [x] ++ e :: β ∈ reduce L := claim510 hn (by simp) hβ (by simpa using h1)
    have hB : γ ++ e :: [x] ∈ reduce L := claim510 hn hγ (by simp) (by simpa using h2)
    by_cases hxx : [x] ++ e :: [x] ∈ reduce L
    · left
      exact ⟨x, by simpa using reduce_delete hn hxx⟩
    · right
      exact ⟨[x], β, γ, [x], by simp, hβ, hγ, by simp, hA, hB, hxx⟩
  · have hα : α ≠ [] := fun h => star1 ⟨h, rfl⟩
    have hδ : δ ≠ [] := fun h => star2 ⟨rfl, h⟩
    have hA : α ++ e :: [x] ∈ reduce L := claim510 hn hα (by simp) (by simpa using h1)
    have hB : [x] ++ e :: δ ∈ reduce L := claim510 hn (by simp) hδ (by simpa using h2)
    by_cases hxx : [x] ++ e :: [x] ∈ reduce L
    · left
      exact ⟨x, by simpa using reduce_delete hn hxx⟩
    · right
      exact ⟨[x], δ, α, [x], by simp, hδ, hα, by simp, hB, hA, hxx⟩

/-- The combination of Lemmas 5.9 and 5.5 used by the reductions, after inserting the neutral
letter twice more between the legs (Claim 5.10). -/
theorem witness (hn : IsNeutral L e) (hnl : ¬ LetterCartesian (reduce L)) :
    (∃ x, [x, x] ∈ reduce L) ∨ ∃ (a : σ) (A₁ B C D : List σ), B ≠ [] ∧ C ≠ [] ∧ D ≠ [] ∧
      a :: A₁ ++ [e, e, e] ++ B ∈ reduce L ∧ C ++ [e, e, e] ++ D ∈ reduce L ∧
      Safe L (a :: A₁ ++ [e, e, e] ++ D) := by
  rcases lemma59 hn hnl with h | ⟨α, β, γ, δ, hfl⟩
  · exact Or.inl h
  right
  obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, h1, h2, h3⟩ := lemma55 hfl
  obtain ⟨a, A₁, rfl⟩ := List.exists_cons_of_ne_nil hα
  have ins3 : ∀ {u v : List σ}, u ≠ [] → u ++ e :: v ∈ reduce L →
      u ++ [e, e, e] ++ v ∈ reduce L := by
    intro u v hu h
    have h' := claim510 hn (θ := u) (η := e :: v) hu (by simp) h
    have h'' := claim510 hn (θ := u) (η := e :: e :: v) hu (by simp) h'
    simpa using h''
  refine ⟨a, A₁, β, γ, δ, hβ, hγ, hδ, ins3 hα h1, ins3 hγ h2, ?_⟩
  have h' := safe_insert hn (u := a :: A₁) (v := e :: δ) (by simpa using h3)
  have h'' := safe_insert hn (u := a :: A₁) (v := e :: e :: δ) (by simpa using h')
  simpa using h''

end Legs

end Proof
