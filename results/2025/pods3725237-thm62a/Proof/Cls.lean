import Proof.Parse

/-!
# Classifying the letters of encoded words
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Enc

open DescriptiveComplexity FirstOrder Language

variable {A : Type} [Language.wtile.Structure A] [Finite A]

set_option quotPrecheck false in
local notation "NN" => (ds (A := A)).length

theorem cell_le (cs : List (Cell A)) (i : ℕ) (hi : i < cs.length) :
    1 + i * (NN + 1) + (NN + 1) ≤ cs.length * (NN + 1) + 1 := by
  have := Nat.mul_le_mul_right (NN + 1) (Nat.succ_le_of_lt hi)
  rw [Nat.add_one_mul] at this
  omega

theorem succ_idx (i : ℕ) : 1 + (i + 1) * (NN + 1) = 1 + i * (NN + 1) + (NN + 1) := by
  rw [Nat.add_one_mul]; omega

open Classical in
/-- Every letter of an encoded word. -/
theorem fmt_classify (cs : List (Cell A)) (p : ℕ) (hp : p < (fmt cs).length) :
    (p = 0 ∧ (fmt cs)[p] = .dollar) ∨ (p = cs.length * (NN + 1) + 1 ∧ (fmt cs)[p] = .fin) ∨
    (∃ i, ∃ hi : i < cs.length, p = 1 + i * (NN + 1) ∧ (fmt cs)[p] = .tile cs[i].t cs[i].r) ∨
    (∃ i o, ∃ hi : i < cs.length, ∃ ho : o < NN, p = 1 + i * (NN + 1) + (o + 1) ∧
      (fmt cs)[p] = .bit (ds (A := A))[o] (decide (cs[i].s (ds (A := A))[o]))
        (decide (Wd.carry cs[i].s (ds (A := A))[o]))) := by
  have hl := fmt_length cs
  rcases idx_cases cs.length (NN + 1) p (by omega) (by omega) with rfl | rfl | ⟨i, j, hi, hj, rfl⟩
  · exact Or.inl ⟨rfl, fmt_zero cs⟩
  · exact Or.inr (Or.inl ⟨rfl, fmt_last cs⟩)
  · rcases j with _ | o
    · obtain ⟨_, e⟩ := fmt_tile cs i hi
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl, by simpa using e⟩))
    · obtain ⟨_, e⟩ := fmt_bit cs i o hi (by omega)
      exact Or.inr (Or.inr (Or.inr ⟨i, o, hi, by omega, rfl, e⟩))

/-- The letter right after the cell `i`: the next tile, or the end. -/
theorem fmt_after (cs : List (Cell A)) (i : ℕ) (hi : i < cs.length) :
    ∃ h : 1 + (i + 1) * (NN + 1) < (fmt cs).length,
      (i + 1 < cs.length ∧ ∃ h' : i + 1 < cs.length,
        (fmt cs)[1 + (i + 1) * (NN + 1)] = .tile cs[i + 1].t cs[i + 1].r) ∨
      (i + 1 = cs.length ∧ (fmt cs)[1 + (i + 1) * (NN + 1)] = .fin) := by
  have hl := fmt_length cs
  have hle := cell_le cs i hi
  refine ⟨by rw [succ_idx]; omega, ?_⟩
  by_cases h : i + 1 < cs.length
  · obtain ⟨_, e⟩ := fmt_tile cs (i + 1) h
    exact Or.inl ⟨h, h, e⟩
  · right
    refine ⟨by omega, ?_⟩
    have e : 1 + (i + 1) * (NN + 1) = cs.length * (NN + 1) + 1 := by
      rw [show i + 1 = cs.length by omega]; omega
    simp only [e]
    exact fmt_last cs

theorem fmt_isBit_iff (cs : List (Cell A)) (p : ℕ) (hp : p < (fmt cs).length) :
    (fmt cs)[p].IsBit ↔ ∃ i o, i < cs.length ∧ o < NN ∧ p = 1 + i * (NN + 1) + (o + 1) := by
  rcases fmt_classify cs p hp with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨i, hi, rfl, e⟩ | ⟨i, o, hi, ho, rfl, e⟩
  · rw [e]
    simp only [Ltr.IsBit, false_iff]
    rintro ⟨i, o, -, -, h⟩
    omega
  · rw [e]
    simp only [Ltr.IsBit, false_iff]
    rintro ⟨i, o, hi, ho, h⟩
    have := cell_le cs i hi
    omega
  · rw [e]
    simp only [Ltr.IsBit, false_iff]
    rintro ⟨i', o, hi', ho, h⟩
    have := idx_inj (cl := NN + 1) (by omega) (by omega : o + 1 < NN + 1)
      (by omega : i * (NN + 1) + 0 = i' * (NN + 1) + (o + 1))
    omega
  · rw [e]
    simp only [Ltr.IsBit, true_iff]
    exact ⟨i, o, hi, ho, rfl⟩

/-- The positions strictly inside a cell after its tile letter are bits. -/
theorem fmt_inner (cs : List (Cell A)) (i : ℕ) (hi : i < cs.length) (k : ℕ)
    (h1 : 1 + i * (NN + 1) < k) (h2 : k < 1 + (i + 1) * (NN + 1)) :
    ∃ o, ∃ ho : o < NN, k = 1 + i * (NN + 1) + (o + 1) := by
  rw [succ_idx] at h2
  exact ⟨k - (1 + i * (NN + 1)) - 1, by omega, by omega⟩

/-- **The first position after `a` whose letter fails `P`**: if all letters strictly between
`a` and `e` satisfy `P` and the letter at `e` fails it, a skip pattern from `a` ends at `e`. -/
theorem skip_end {α : Type} (u : List α) (P : α → Prop) (a b e : ℕ) (hb : b < u.length)
    (he : e < u.length) (hab : a < b) (hae : a < e)
    (hmid : ∀ k (h1 : a < k) (h2 : k < b), P (u[k]'(by omega)))
    (hstop : ¬P u[b]) (hemid : ∀ k (h1 : a < k) (h2 : k < e), P (u[k]'(by omega)))
    (hestop : ¬P u[e]) : b = e := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hstop (hemid b hab h)
  · exact hestop (hmid e hae h)

end Enc
