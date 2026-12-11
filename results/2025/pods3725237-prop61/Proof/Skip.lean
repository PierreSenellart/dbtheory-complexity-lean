import Proof.Lang

/-! # The skipping phase of the gadgets `G_y` and `G₀`

Between the first and the last block of a factor, the gadgets skip letters, checking that exactly
one row starts in between. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

/-- Cells and `D` only. -/
def NoH (z : List (Fin 8)) : Prop := ∀ ℓ ∈ z, isCell ℓ = true ∨ ℓ = LD

/-- The letters between the first block and the cells of the last block (the start letter of the
last block included): exactly one row start. -/
def ShapeV (v : List (Fin 8)) : Prop :=
  v = [LH] ∨ (∃ z, NoH z ∧ v = LH :: (z ++ [LD])) ∨ (∃ x, NoH x ∧ v = LD :: (x ++ [LH])) ∨
    ∃ x z, NoH x ∧ NoH z ∧ v = LD :: (x ++ LH :: (z ++ [LD]))

theorem isStart_iff (ℓ : Fin 8) : isStart ℓ = true ↔ ℓ = LH ∨ ℓ = LD := by
  simp [isStart]

theorem LH_ne_LD : LH ≠ LD := by decide

theorem NoH.cons {ℓ : Fin 8} {z : List (Fin 8)} (h : isCell ℓ = true ∨ ℓ = LD) (hz : NoH z) :
    NoH (ℓ :: z) := by
  intro ℓ' h'
  rcases List.mem_cons.mp h' with rfl | h'
  · exact h
  · exact hz ℓ' h'

theorem NoH.append {x z : List (Fin 8)} (hx : NoH x) (hz : NoH z) : NoH (x ++ z) := by
  intro ℓ h
  rcases List.mem_append.mp h with h | h
  · exact hx ℓ h
  · exact hz ℓ h

theorem NoH.nil : NoH [] := by intro ℓ h; simp at h

theorem NoH.count {z : List (Fin 8)} (hz : NoH z) : z.count LH = 0 := by
  rw [List.count_eq_zero]
  intro h
  rcases hz LH h with h | h
  · simp [LH, isCell] at h
  · exact LH_ne_LD h

variable {S : Type} (M : NFA (Fin 8) S) (E A0 A1 BS : S)
  (hE : ∀ ℓ t, t ∈ M.step E ℓ ↔ (ℓ = LD ∧ t = A0) ∨ (ℓ = LH ∧ (t = A1 ∨ t = BS)))
  (hA0 : ∀ ℓ t, t ∈ M.step A0 ℓ ↔
    ((isCell ℓ = true ∨ ℓ = LD) ∧ t = A0) ∨ (ℓ = LH ∧ (t = A1 ∨ t = BS)))
  (hA1 : ∀ ℓ t, t ∈ M.step A1 ℓ ↔ ((isCell ℓ = true ∨ ℓ = LD) ∧ t = A1) ∨ (ℓ = LD ∧ t = BS))
include hE hA0 hA1

omit hE in
theorem readA1 : ∀ z : List (Fin 8), NoH z → Reach M A1 z A1
  | [], _ => by simp
  | ℓ :: z, hz => by
    rw [reach_cons]
    exact ⟨A1, (hA1 ℓ A1).mpr (Or.inl ⟨hz ℓ List.mem_cons_self, rfl⟩),
      readA1 z fun ℓ' h => hz ℓ' (List.mem_cons_of_mem _ h)⟩

omit hE in
theorem readA0 : ∀ z : List (Fin 8), NoH z → Reach M A0 z A0
  | [], _ => by simp
  | ℓ :: z, hz => by
    rw [reach_cons]
    exact ⟨A0, (hA0 ℓ A0).mpr (Or.inl ⟨hz ℓ List.mem_cons_self, rfl⟩),
      readA0 z fun ℓ' h => hz ℓ' (List.mem_cons_of_mem _ h)⟩

theorem skip_complete {v : List (Fin 8)} (hv : ShapeV v) : Reach M E v BS := by
  rcases hv with rfl | ⟨z, hz, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, z, hx, hz, rfl⟩
  · exact reach_single.mpr ((hE _ _).mpr (Or.inr ⟨rfl, Or.inr rfl⟩))
  · rw [reach_cons]
    exact ⟨A1, (hE _ _).mpr (Or.inr ⟨rfl, Or.inl rfl⟩), reach_append.mpr ⟨A1,
      readA1 M A0 A1 BS hA0 hA1 z hz, reach_single.mpr ((hA1 _ _).mpr (Or.inr ⟨rfl, rfl⟩))⟩⟩
  · rw [reach_cons]
    exact ⟨A0, (hE _ _).mpr (Or.inl ⟨rfl, rfl⟩), reach_append.mpr ⟨A0,
      readA0 M A0 A1 BS hA0 hA1 x hx, reach_single.mpr ((hA0 _ _).mpr (Or.inr ⟨rfl, Or.inr rfl⟩))⟩⟩
  · rw [reach_cons]
    refine ⟨A0, (hE _ _).mpr (Or.inl ⟨rfl, rfl⟩), reach_append.mpr ⟨A0,
      readA0 M A0 A1 BS hA0 hA1 x hx, ?_⟩⟩
    rw [reach_cons]
    exact ⟨A1, (hA0 _ _).mpr (Or.inr ⟨rfl, Or.inl rfl⟩), reach_append.mpr ⟨A1,
      readA1 M A0 A1 BS hA0 hA1 z hz, reach_single.mpr ((hA1 _ _).mpr (Or.inr ⟨rfl, rfl⟩))⟩⟩

/-- **Skipping, soundness**: a run from the end of the first block that has left the skipping
states went through the start of the last block after a word of the right shape. -/
theorem skip_sound {w : List (Fin 8)} {t : S}
    (h : Reach M E w t) (ht : t ∉ ({E, A0, A1} : Set S)) :
    ∃ v w', w = v ++ w' ∧ ShapeV v ∧ Reach M BS w' t := by
  -- from `A1`, after a row start (the prefix `x` read since the end of the block)
  have fromA1 : ∀ (w : List (Fin 8)) (pre : List (Fin 8)),
      (pre = [LH] ∨ (∃ z, NoH z ∧ pre = LH :: z) ∨
        (∃ x z, NoH x ∧ NoH z ∧ pre = LD :: (x ++ LH :: z))) →
      Reach M A1 w t → ∃ v w', w = v ++ w' ∧ ShapeV (pre ++ v) ∧ Reach M BS w' t := by
    intro w
    induction w with
    | nil =>
      intro pre _ h
      rw [reach_nil] at h
      subst h
      exact absurd (by simp) ht
    | cons ℓ w ih =>
      intro pre hpre h
      rw [reach_cons] at h
      obtain ⟨s', hs', h⟩ := h
      rw [hA1] at hs'
      rcases hs' with ⟨hℓ, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨v, w', rfl, hv, hw'⟩ := ih (pre ++ [ℓ]) (by
          rcases hpre with rfl | ⟨z, hz, rfl⟩ | ⟨x, z, hx, hz, rfl⟩
          · exact Or.inr (Or.inl ⟨[ℓ], NoH.cons hℓ NoH.nil, rfl⟩)
          · exact Or.inr (Or.inl ⟨z ++ [ℓ], hz.append (NoH.cons hℓ NoH.nil), by simp⟩)
          · exact Or.inr (Or.inr ⟨x, z ++ [ℓ], hx, hz.append (NoH.cons hℓ NoH.nil), by simp⟩))
          h
        exact ⟨ℓ :: v, w', rfl, by simpa using hv, hw'⟩
      · refine ⟨[LD], w, rfl, ?_, h⟩
        rcases hpre with rfl | ⟨z, hz, rfl⟩ | ⟨x, z, hx, hz, rfl⟩
        · exact Or.inr (Or.inl ⟨[], NoH.nil, rfl⟩)
        · exact Or.inr (Or.inl ⟨z, hz, by simp⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨x, z, hx, hz, by simp⟩))
  -- from `A0`, before the row start
  have fromA0 : ∀ (w : List (Fin 8)) (x : List (Fin 8)), NoH x →
      Reach M A0 w t → ∃ v w', w = v ++ w' ∧ ShapeV (LD :: x ++ v) ∧ Reach M BS w' t := by
    intro w
    induction w with
    | nil =>
      intro x _ h
      rw [reach_nil] at h
      subst h
      exact absurd (by simp) ht
    | cons ℓ w ih =>
      intro x hx h
      rw [reach_cons] at h
      obtain ⟨s', hs', h⟩ := h
      rw [hA0] at hs'
      rcases hs' with ⟨hℓ, rfl⟩ | ⟨rfl, rfl | rfl⟩
      · obtain ⟨v, w', rfl, hv, hw'⟩ := ih (x ++ [ℓ]) (hx.append (NoH.cons hℓ NoH.nil)) h
        exact ⟨ℓ :: v, w', rfl, by simpa using hv, hw'⟩
      · obtain ⟨v, w', rfl, hv, hw'⟩ := fromA1 w (LD :: (x ++ LH :: [])) (Or.inr (Or.inr
          ⟨x, [], hx, NoH.nil, rfl⟩)) h
        exact ⟨LH :: v, w', rfl, by simpa using hv, hw'⟩
      · exact ⟨[LH], w, rfl, Or.inr (Or.inr (Or.inl ⟨x, hx, by simp⟩)), h⟩
  cases w with
  | nil =>
    rw [reach_nil] at h
    subst h
    exact absurd (by simp) ht
  | cons ℓ w =>
    rw [reach_cons] at h
    obtain ⟨s', hs', h⟩ := h
    rw [hE] at hs'
    rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · obtain ⟨v, w', rfl, hv, hw'⟩ := fromA0 w [] NoH.nil h
      exact ⟨LD :: v, w', rfl, by simpa using hv, hw'⟩
    · obtain ⟨v, w', rfl, hv, hw'⟩ := fromA1 w [LH] (Or.inl rfl) h
      exact ⟨LH :: v, w', rfl, by simpa using hv, hw'⟩
    · exact ⟨[LH], w, rfl, Or.inl rfl, h⟩

end Proof
