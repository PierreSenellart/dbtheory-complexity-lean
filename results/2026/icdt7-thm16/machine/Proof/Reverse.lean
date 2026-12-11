import Proof.Rank

/-! `r^dsc_Max` on the reversed matrix is the mirror image of `r^asc_Max`. -/

namespace Thm16

open Problem

theorem precedes_total (r : Param) {N : ℕ} (R : Fin N → List ℚ) {i j : Fin N} (hij : i ≠ j) :
    precedes r R i j = true ↔ precedes r R j i = false := by
  simp only [precedes]
  rcases hji : ahead r (R j) (R i) with _ | _
  · rcases hij' : ahead r (R i) (R j) with _ | _
    · rcases lt_trichotomy i j with h | h | h
      · simp [h, not_lt.2 h.le]
      · exact absurd h hij
      · simp [h, not_lt.2 h.le]
    · simp
  · simp [ahead_asymm r _ _ hji]

/-- Ranks of `r^dsc_Max` on rows reindexed by an order-reversing bijection. -/
theorem rank_dsc_reverse {N : ℕ} (R : Fin N → List ℚ) {N' : ℕ} (e : Fin N' ≃ Fin N)
    (he : ∀ i j, j < i ↔ e i < e j) (i : Fin N') :
    rank .maxDsc (fun k => R (e k)) i + rank .maxAsc R (e i) = N + 1 := by
  unfold rank
  have h1 : (Finset.univ.filter fun j => precedes .maxDsc (fun k => R (e k)) j i = true).card =
      (Finset.univ.filter fun j' => precedes .maxAsc R (e i) j' = true).card := by
    apply Finset.card_bij (fun j _ => e j)
    · intro j hj
      simp only [precedes, ahead] at hj ⊢
      simpa [he] using hj
    · intro a _ b _ hab; exact e.injective hab
    · intro b hb
      refine ⟨e.symm b, ?_, by simp⟩
      simp only [precedes, ahead] at hb ⊢
      simpa [he] using hb
  have h2 : (Finset.univ.filter fun j' => precedes .maxAsc R (e i) j' = true).card +
      (Finset.univ.filter fun j' => precedes .maxAsc R j' (e i) = true).card + 1 = N := by
    have hsplit : (Finset.univ.filter fun j' => precedes .maxAsc R (e i) j' = true) =
        (Finset.univ.erase (e i)).filter fun j' => ¬precedes .maxAsc R j' (e i) = true := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hj : j' = e i
      · subst hj; simp [precedes_self]
      · rw [precedes_total _ _ (Ne.symm hj)]; simp [hj]
    have hsplit2 : (Finset.univ.filter fun j' => precedes .maxAsc R j' (e i) = true) =
        (Finset.univ.erase (e i)).filter fun j' => precedes .maxAsc R j' (e i) = true := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hj : j' = e i
      · subst hj; simp [precedes_self]
      · simp [hj]
    rw [hsplit, hsplit2, add_comm (Finset.card _), Finset.card_filter_add_card_filter_not,
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    have : 0 < N := (e i).pos
    omega
  omega

theorem sup_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℕ) :
    (Finset.univ.sup fun a => f (e a)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun a _ => Finset.le_sup (f := f) (Finset.mem_univ _)
  · refine Finset.sup_le fun b _ => ?_
    have := Finset.le_sup (f := fun a => f (e a)) (Finset.mem_univ (e.symm b))
    simpa using this

theorem maxDisplacement_dsc_reverse {N : ℕ} (R₀ R : Fin N → List ℚ) {N' : ℕ}
    (e : Fin N' ≃ Fin N) (he : ∀ i j, j < i ↔ e i < e j) :
    maxDisplacement (rank .maxDsc fun k => R₀ (e k)) (rank .maxDsc fun k => R (e k)) =
      maxDisplacement (rank .maxAsc R₀) (rank .maxAsc R) := by
  unfold maxDisplacement
  rw [← sup_equiv e]
  congr 1
  ext i
  have h1 := rank_dsc_reverse R₀ e he i
  have h2 := rank_dsc_reverse R e he i
  omega

/-- The order-reversing bijection between the indices of a list and of its reverse. -/
def revEquiv {α : Type*} (l : List α) : Fin l.reverse.length ≃ Fin l.length where
  toFun i := ⟨l.length - 1 - i, by have := i.2; simp at this; omega⟩
  invFun i := ⟨l.length - 1 - i, by have := i.2; simp; omega⟩
  left_inv i := by ext; have := i.2; simp at this ⊢; omega
  right_inv i := by ext; have := i.2; simp; omega

theorem revEquiv_lt {α : Type*} (l : List α) (i j : Fin l.reverse.length) :
    j < i ↔ revEquiv l i < revEquiv l j := by
  have := i.2; have := j.2
  simp only [List.length_reverse] at *
  simp only [revEquiv, Equiv.coe_fn_mk, Fin.lt_def]
  omega

theorem get_reverse_revEquiv {α : Type*} (l : List α) (i : Fin l.reverse.length) :
    l.reverse.get i = l.get (revEquiv l i) := by
  simp [revEquiv, List.getElem_reverse]

theorem numCols_of_rows {M : List (List Bool)} {W : ℕ} (hM : M ≠ [])
    (hrows : ∀ row ∈ M, row.length = W) : numCols M = W := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hM
  simp [numCols, hrows a List.mem_cons_self]

theorem wellFormed_of_rows {M : List (List Bool)} {W : ℕ} (hM : M ≠ [])
    (hrows : ∀ row ∈ M, row.length = W) : WellFormed M = true := by
  unfold WellFormed
  rw [numCols_of_rows hM hrows]
  simpa using hrows

theorem count_eq_sum (r : Param) {M : List (List Bool)} {W : ℕ} (hM : M ≠ [])
    (hrows : ∀ row ∈ M, row.length = W) :
    count r M = ∑ u : Fin W → Bool, effect r M u := by
  unfold count
  rw [if_pos (wellFormed_of_rows hM hrows), numCols_of_rows hM hrows]

theorem weightedRows_reverse (M : List (List Bool)) (u : List ℚ) (i : Fin M.reverse.length) :
    weightedRows M.reverse u i = weightedRows M u (revEquiv M i) := by
  simp only [weightedRows]
  rw [get_reverse_revEquiv]

/-- Counting for `r^dsc_Max` on the reversed matrix equals counting for `r^asc_Max`. -/
theorem count_maxDsc_reverse {M : List (List Bool)} {W : ℕ} (hM : M ≠ [])
    (hrows : ∀ row ∈ M, row.length = W) :
    count .maxDsc M.reverse = count .maxAsc M := by
  have hM' : M.reverse ≠ [] := by simpa using hM
  have hrows' : ∀ row ∈ M.reverse, row.length = W := fun row h => hrows row (by simpa using h)
  rw [count_eq_sum _ hM hrows, count_eq_sum _ hM' hrows']
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold effect
  have h1 : weightedRows M.reverse (List.replicate W 1) =
      fun k => weightedRows M (List.replicate W 1) (revEquiv M k) :=
    funext fun k => weightedRows_reverse M _ k
  have h2 : weightedRows M.reverse (weightVector u) =
      fun k => weightedRows M (weightVector u) (revEquiv M k) :=
    funext fun k => weightedRows_reverse M _ k
  rw [h1, h2, maxDisplacement_dsc_reverse _ _ (revEquiv M) (revEquiv_lt M)]

end Thm16
