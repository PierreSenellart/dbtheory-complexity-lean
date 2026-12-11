import Proof.Hamming

open Finset

namespace ProofCore

/-- Proposition 1 of the paper: if `h` negatives are strictly closer to `z` than some positive,
the `(2h-1)`-NN classifier outputs `0` (when there are exactly `h` positives). -/
theorem not_knnPos {h : ℕ} {pos neg : Finset (List Bool)} (hdisj : Disjoint pos neg)
    (hpos : pos.card = h) {z : List Bool} (A : Finset (List Bool)) (hA : A ⊆ neg)
    (hAc : h ≤ A.card) (p : List Bool) (hp : p ∈ pos)
    (hlt : ∀ a ∈ A, Problem.hamming z a < Problem.hamming z p) :
    ¬ Problem.knnPos (2 * h - 1) pos neg z := by
  rintro ⟨T, hT, hcard, hmaj, hle⟩
  have hsub : T.filter (fun t => t ∈ pos) ⊆ pos := fun t ht => (Finset.mem_filter.1 ht).2
  have hc1 : (T.filter (fun t => t ∈ pos)).card ≤ h := hpos ▸ Finset.card_le_card hsub
  have hc2 : h ≤ (T.filter (fun t => t ∈ pos)).card := by omega
  have heq : T.filter (fun t => t ∈ pos) = pos :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hpT : p ∈ T := by
    rw [← heq] at hp; exact (Finset.mem_filter.1 hp).1
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun t => t ∈ pos)
  have hnot : ¬ A ⊆ T := by
    intro hAT
    have : A ⊆ T.filter (fun t => ¬ t ∈ pos) := by
      intro a ha
      refine Finset.mem_filter.2 ⟨hAT ha, fun hap => ?_⟩
      exact Finset.disjoint_left.1 hdisj hap (hA ha)
    have := Finset.card_le_card this
    omega
  obtain ⟨a, haA, haT⟩ := Finset.not_subset.1 hnot
  have := hle p hpT a (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (hA haA), haT⟩)
  exact absurd (hlt a haA) (not_lt.2 this)

theorem exists_smallest {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℕ) :
    ∀ j ≤ s.card, ∃ A ⊆ s, A.card = j ∧ ∀ a ∈ A, ∀ b ∈ s \ A, g a ≤ g b := by
  intro j
  induction j with
  | zero => intro _; exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨A, hAs, hAc, hA⟩ := ih (by omega)
    have hne : (s \ A).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hAs]; omega
    obtain ⟨b0, hb0, hmin⟩ := Finset.exists_min_image (s \ A) g hne
    have hb0A : b0 ∉ A := (Finset.mem_sdiff.1 hb0).2
    refine ⟨insert b0 A, Finset.insert_subset (Finset.mem_sdiff.1 hb0).1 hAs, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hb0A, hAc]
    · intro a ha b hb
      have hb' : b ∈ s \ A := by
        rw [Finset.mem_sdiff] at hb ⊢
        exact ⟨hb.1, fun h => hb.2 (Finset.mem_insert_of_mem h)⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hmin b hb'
      · exact hA a ha b hb'

/-- If every positive is at least as close as every negative, the `(2h-1)`-NN classifier
outputs `1`. -/
theorem knnPos_of_le {h : ℕ} (hh : 1 ≤ h) {pos neg : Finset (List Bool)} (hdisj : Disjoint pos neg)
    (hpos : pos.card = h) (hneg : h - 1 ≤ neg.card) {z : List Bool}
    (hdom : ∀ p ∈ pos, ∀ n ∈ neg, Problem.hamming z p ≤ Problem.hamming z n) :
    Problem.knnPos (2 * h - 1) pos neg z := by
  obtain ⟨A, hAn, hAc, hA⟩ := exists_smallest neg (Problem.hamming z) (h - 1) hneg
  have hdA : Disjoint pos A := Finset.disjoint_of_subset_right hAn hdisj
  refine ⟨pos ∪ A, Finset.union_subset_union (le_refl _) hAn, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdA]; omega
  · have : (pos ∪ A).filter (fun t => t ∈ pos) = pos := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_union]
      tauto
    rw [this]; omega
  · intro y hy w hw
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, not_or] at hw
    obtain ⟨hw1 | hw1, hw2, hw3⟩ := hw
    · exact absurd hw1 hw2
    rcases Finset.mem_union.1 hy with hy | hy
    · exact hdom y hy w hw1
    · exact hA y hy w (Finset.mem_sdiff.2 ⟨hw1, hw3⟩)

end ProofCore
