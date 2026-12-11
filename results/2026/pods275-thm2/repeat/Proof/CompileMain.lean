import Proof.Complete

/-!
# The compilation theorem
-/

namespace Proof

open Problem DescriptiveComplexity FinSat

section Main

variable {A : Type} [FirstOrder.Language.finsat.Structure A] [Fintype A] (a0 : A)
  (els : List A) (rn : Sym A → ℕ)

open Classical

theorem poly_iff (hels : a0 ∈ els) (D : Str) :
    1 + ∑ i : BIdx a0, cntO D (mono a0 els rn i.1.1 i.1.2) <
        ∑ i : SIdx a0, cntO D (mono a0 els rn i.1.1 i.1.2) ↔
      1 ≤ NU els rn D ∧ IsWF A ∧ Tight a0 els rn D := by
  have hs : ∑ i : SIdx a0, cntO D (mono a0 els rn i.1.1 i.1.2) =
      1 + NU els rn D * ((if IsWF A then 1 else 0) + smallS a0 els rn D) := by
    rw [sum_small a0 els rn D hels, St_wfA a0 els rn D hels]; unfold smallS; ring
  have hb : ∑ i : BIdx a0, cntO D (mono a0 els rn i.1.1 i.1.2) = NU els rn D * bigS a0 els rn D := by
    rw [sum_big a0 els rn D hels]; unfold bigS; ring
  obtain ⟨hle, heq⟩ := small_le_big a0 els rn D hels
  rw [hs, hb, ← heq]
  constructor
  · intro h
    have h' : NU els rn D * bigS a0 els rn D <
        NU els rn D * ((if IsWF A then 1 else 0) + smallS a0 els rn D) := by omega
    have hN : 0 < NU els rn D := by
      by_contra h0
      simp only [not_lt, Nat.le_zero] at h0
      rw [h0] at h'; simp at h'
    have hBS := Nat.lt_of_mul_lt_mul_left h'
    by_cases hwf : IsWF A
    · rw [if_pos hwf] at hBS
      exact ⟨hN, hwf, by omega⟩
    · rw [if_neg hwf] at hBS; omega
  · rintro ⟨hN, hwf, hT⟩
    rw [if_pos hwf, hT]
    have := Nat.mul_lt_mul_of_pos_left (show bigS a0 els rn D < 1 + bigS a0 els rn D by omega)
      (show 0 < NU els rn D by omega)
    omega

/-- **The compilation theorem.** -/
theorem compile (hels : ∀ a, a ∈ els) (hrn : Function.Injective rn) :
    FinSatOn A ↔ ∃ D : Str, 1 + ∑ i : BIdx a0, cntO D (mono a0 els rn i.1.1 i.1.2) <
        ∑ i : SIdx a0, cntO D (mono a0 els rn i.1.1 i.1.2) := by
  constructor
  · intro h
    obtain ⟨D, h1, h2, h3⟩ := complete a0 els rn hrn hels h
    exact ⟨D, (poly_iff a0 els rn (hels a0) D).mpr ⟨h1, h2, h3⟩⟩
  · rintro ⟨D, h⟩
    obtain ⟨h1, h2, h3⟩ := (poly_iff a0 els rn (hels a0) D).mp h
    exact sound a0 els rn D h1 h2 h3

end Main

end Proof
