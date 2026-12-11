import Mathlib

/-!
# Beta weights and null players

`beta k m = k! m! / (k + m + 1)!` is the Shapley weight of a coalition of size `k` among
`k + m + 1` players. Players that never matter can be summed out (`sum_null`), and players whose
presence kills the contribution can be removed by shifting the weight (`sum_forced`).
-/

open Finset

namespace ShapleyComb

/-- The Beta weight `k! m! / (k + m + 1)!`. -/
def beta (k m : ℕ) : ℚ := ((k.factorial * m.factorial : ℕ) : ℚ) / ((k + m + 1).factorial : ℕ)

theorem beta_add (k m : ℕ) : beta k (m + 1) + beta (k + 1) m = beta k m := by
  unfold beta
  have h1 : (k + (m + 1) + 1) = (k + m + 1) + 1 := by ring
  have h2 : (k + 1 + m + 1) = (k + m + 1) + 1 := by ring
  rw [h1, h2]
  push_cast
  rw [Nat.factorial_succ (k + m + 1), Nat.factorial_succ m, Nat.factorial_succ k]
  have : ((k + m + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
  push_cast
  ring

theorem beta_pos (k m : ℕ) : 0 < beta k m := by
  unfold beta
  have := Nat.factorial_pos k
  have := Nat.factorial_pos m
  have := Nat.factorial_pos (k + m + 1)
  positivity

/-- The weight `k! (n - 1 - k)! / n!` is `beta k (n - 1 - k)`. -/
theorem weight_eq_beta {n k : ℕ} (hk : k < n) :
    ((k.factorial * (n - 1 - k).factorial : ℕ) : ℚ) / (n.factorial : ℕ) = beta k (n - 1 - k) := by
  unfold beta
  congr 3
  omega

variable {X : Type*} [DecidableEq X]

/-- **Null players** can be summed out. -/
theorem sum_null (A Z : Finset X) (h : Disjoint A Z) (r : ℕ) (g : Finset X → ℚ) :
    ∑ B ∈ (A ∪ Z).powerset, beta B.card (r + (A ∪ Z).card - B.card) * g (B ∩ A) =
      ∑ B ∈ A.powerset, beta B.card (r + A.card - B.card) * g B := by
  induction Z using Finset.induction_on with
  | empty =>
    simp only [union_empty]
    refine sum_congr rfl fun B hB => ?_
    rw [inter_eq_left.2 (mem_powerset.1 hB)]
  | insert z Z hz ih =>
    have hzA : z ∉ A := fun hm => disjoint_left.1 h hm (mem_insert_self z Z)
    have hAZ : Disjoint A Z := disjoint_of_subset_right (subset_insert z Z) h
    have hzAZ : z ∉ A ∪ Z := by simp [hzA, hz]
    rw [← ih hAZ, show A ∪ insert z Z = insert z (A ∪ Z) by ext; simp,
      sum_powerset_insert hzAZ, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have htc : t.card ≤ (A ∪ Z).card := card_le_card (mem_powerset.1 ht)
    have hzt : z ∉ t := fun hm => hzAZ (mem_powerset.1 ht hm)
    rw [card_insert_of_notMem hzAZ, card_insert_of_notMem hzt,
      show insert z t ∩ A = t ∩ A by ext x; simp; intro hx hxz; exact absurd (hxz ▸ hx) hzA]
    rw [← add_mul]
    congr 1
    rw [← beta_add t.card (r + (A ∪ Z).card - t.card)]
    congr 2 <;> omega

/-- **Players forced out**: the contributions of the coalitions meeting `Z` vanish. -/
theorem sum_forced (A Z : Finset X) (h : Disjoint A Z) (r : ℕ) (g : Finset X → ℚ) :
    ∑ B ∈ (A ∪ Z).powerset,
        beta B.card (r + (A ∪ Z).card - B.card) * (if Disjoint B Z then g B else 0) =
      ∑ B ∈ A.powerset, beta B.card (r + Z.card + A.card - B.card) * g B := by
  simp only [mul_ite, mul_zero]
  rw [← sum_filter]
  have hfil : (A ∪ Z).powerset.filter (fun B => Disjoint B Z) = A.powerset := by
    ext B
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases mem_union.1 (h1 hx) with h3 | h3
      · exact h3
      · exact absurd h3 (disjoint_left.1 h2 hx)
    · intro hB
      exact ⟨hB.trans subset_union_left, disjoint_of_subset_left hB h⟩
  rw [hfil, card_union_of_disjoint h]
  refine sum_congr rfl fun B _ => ?_
  congr 2
  omega

end ShapleyComb
