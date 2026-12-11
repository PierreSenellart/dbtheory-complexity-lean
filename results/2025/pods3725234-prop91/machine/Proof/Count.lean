import Problem

/-!
# Counting lemmas for `p`-BMCF

Auxiliary lemmas relating the column-flipping weight `Problem.flippedWeight` to list counts and to
set differences.
-/

namespace BMCF

/-- Counting the `true` entries of a list by summing over the positions `j < n`. -/
theorem sum_getD_eq_count (l : List Bool) (n : ℕ) (h : l.length ≤ n) :
    ∑ j : Fin n, (if l.getD j false = true then 1 else 0) = l.count true := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp at h
    | succ m =>
      rw [Fin.sum_univ_succ]
      simp only [List.length_cons] at h
      have := ih m (by omega)
      simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, this,
        List.count_cons]
      cases a <;> simp [Nat.add_comm]

/-- The positions `j < n` holding `true` in a list of length at most `n` are as many as its
`true` entries. -/
theorem card_filter_getD (l : List Bool) (n : ℕ) (h : l.length ≤ n) :
    (Finset.univ.filter (fun j : Fin n => l.getD j false = true)).card = l.count true := by
  rw [Finset.card_filter]
  exact sum_getD_eq_count l n h

/-- The support of a row: the columns holding a `1`. -/
def support {n : ℕ} (r : List Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => r.getD j false = true)

theorem mem_support {n : ℕ} {r : List Bool} {j : Fin n} :
    j ∈ support r ↔ r.getD j false = true := by
  simp [support]

/-- The flipped weight of a row is the size of the symmetric difference of its support and `T`. -/
theorem flippedWeight_eq {n : ℕ} (T : Finset (Fin n)) (r : List Bool) :
    Problem.flippedWeight T r = (support r \ T).card + (T \ support r).card := by
  unfold Problem.flippedWeight
  rw [← Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff,
    mem_support]
  by_cases hj : j ∈ T <;> cases r.getD j false <;> simp [hj]

/-- A row is light exactly when its support meets `T` in more than half of the support. -/
theorem light_iff {n : ℕ} (T : Finset (Fin n)) (r : List Bool) :
    Problem.flippedWeight T r + 1 ≤ T.card ↔
      (support (n := n) r).card + 1 ≤ 2 * (support (n := n) r ∩ T).card := by
  rw [flippedWeight_eq]
  have h1 := Finset.card_sdiff_add_card_inter (support r) T
  have h2 := Finset.card_sdiff_add_card_inter T (support r)
  rw [Finset.inter_comm] at h2
  omega

end BMCF
