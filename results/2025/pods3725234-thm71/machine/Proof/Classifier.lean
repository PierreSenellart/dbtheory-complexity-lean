import Problem

/-!
# A counting characterization of the optimistic k-NN classifier

For `k = 2p + 1` and `|S⁺ ∪ S⁻| ≥ k`, `f^k(x̄) = 1` exactly when, for some radius `r`, at least
`p + 1` positive points are at distance at most `r` from `x̄`, and at most `p` negative points
(not in `S⁺`) are at distance less than `r`.
-/

namespace Proof

open Problem

theorem hamming_le_length (u v : List Bool) : hamming u v ≤ u.length := by
  unfold hamming
  exact (List.length_filter_le _ _).trans (by simp)

/-- **Criterion for the optimistic classifier.** -/
theorem classifiesPositive_iff (p : ℕ) (Sp Sm : Finset (List Bool)) (x : List Bool)
    (hcard : 2 * p + 1 ≤ (Sp ∪ Sm).card) :
    classifiesPositive (2 * p + 1) Sp Sm x ↔
      ∃ r, p + 1 ≤ (Sp.filter fun v => hamming x v ≤ r).card ∧
        ((Sm \ Sp).filter fun v => hamming x v < r).card ≤ p := by
  classical
  constructor
  · rintro ⟨T, hTU, hTcard, hmaj, hord⟩
    have hTne : T.Nonempty := by
      rw [← Finset.card_pos, hTcard]; omega
    obtain ⟨v0, hv0T, hv0⟩ := Finset.exists_max_image T (fun v => hamming x v) hTne
    refine ⟨hamming x v0, ?_, ?_⟩
    · have hsub : T.filter (fun t => t ∈ Sp) ⊆ Sp.filter fun v => hamming x v ≤ hamming x v0 := by
        intro t ht
        rw [Finset.mem_filter] at ht ⊢
        exact ⟨ht.2, hv0 t ht.1⟩
      have := Finset.card_le_card hsub
      omega
    · have hsub : ((Sm \ Sp).filter fun v => hamming x v < hamming x v0) ⊆
          T.filter (fun t => ¬ t ∈ Sp) := by
        intro z hz
        rw [Finset.mem_filter, Finset.mem_sdiff] at hz
        rw [Finset.mem_filter]
        refine ⟨?_, hz.1.2⟩
        by_contra hzT
        have := hord v0 hv0T z (by
          rw [Finset.mem_sdiff, Finset.mem_union]; exact ⟨Or.inr hz.1.1, hzT⟩)
        omega
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_filter_add_card_filter_not (s := T) (fun t => t ∈ Sp)
      omega
  · rintro ⟨rs, hA, hB⟩
    set U := Sp ∪ Sm with hU
    set d : List Bool → ℕ := fun v => hamming x v with hd
    have hex : ∃ r, 2 * p + 1 ≤ (U.filter fun v => d v ≤ r).card := by
      refine ⟨x.length, ?_⟩
      rw [Finset.filter_true_of_mem fun v _ => hamming_le_length x v]
      exact hcard
    classical
    obtain ⟨r1, hr1spec, hr1min⟩ : ∃ r1, 2 * p + 1 ≤ (U.filter fun v => d v ≤ r1).card ∧
        ∀ r < r1, ¬ 2 * p + 1 ≤ (U.filter fun v => d v ≤ r).card :=
      ⟨Nat.find hex, Nat.find_spec hex, fun r hr => Nat.find_min hex hr⟩
    set A := U.filter fun v => d v < r1 with hAdef
    set B := U.filter fun v => d v = r1 with hBdef
    have hAcard : A.card ≤ 2 * p := by
      rcases Nat.eq_zero_or_pos r1 with h0 | hpos
      · have : A = ∅ := by
          rw [hAdef, Finset.filter_eq_empty_iff]; intro v _; omega
        rw [this]; simp
      · have hmin := hr1min (r1 - 1) (by omega)
        have : A = U.filter fun v => d v ≤ r1 - 1 := by
          rw [hAdef]; apply Finset.filter_congr; intro v _; omega
        rw [this]; omega
    have hAB : A.card + B.card = (U.filter fun v => d v ≤ r1).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext v; simp only [hAdef, hBdef, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_ge (d v) r1 with h | h
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨h1, by omega⟩
      · rw [Finset.disjoint_filter]; intro v _ h; omega
    set need := 2 * p + 1 - A.card with hneed
    set BP := B.filter fun v => v ∈ Sp with hBP
    have hBPB : BP ⊆ B := Finset.filter_subset _ _
    -- choose `C ⊆ B` of size `need`, preferring positive points
    obtain ⟨C, hCB, hCcard, hCcase⟩ : ∃ C ⊆ B, C.card = need ∧ (C ⊆ BP ∨ BP ⊆ C) := by
      by_cases hc : need ≤ BP.card
      · obtain ⟨C, hC, hCc⟩ := Finset.exists_subset_card_eq hc
        exact ⟨C, hC.trans hBPB, hCc, Or.inl hC⟩
      · obtain ⟨C, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq (n := need) hBPB (by omega) (by omega)
        exact ⟨C, h2, h3, Or.inr h1⟩
    have hdisj : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro v hvA hvC
      have h1 := (Finset.mem_filter.1 hvA).2
      have h2 := (Finset.mem_filter.1 (hCB hvC)).2
      omega
    refine ⟨A ∪ C, ?_, ?_, ?_, ?_⟩
    · exact Finset.union_subset (Finset.filter_subset _ _)
        (hCB.trans (Finset.filter_subset _ _))
    · rw [Finset.card_union_of_disjoint hdisj]; omega
    · -- majority
      suffices h : p + 1 ≤ ((A ∪ C).filter fun t => t ∈ Sp).card by omega
      rcases hCcase with hC | hC
      · -- `C` consists of positive points
        by_cases hr : r1 ≤ rs
        · have hsub : (A ∪ C).filter (fun t => ¬ t ∈ Sp) ⊆
              (Sm \ Sp).filter fun v => hamming x v < rs := by
            intro t ht
            rw [Finset.mem_filter, Finset.mem_union] at ht
            rcases ht with ⟨htA | htC, hn⟩
            · rw [Finset.mem_filter] at htA ⊢
              have hU' := htA.1
              rw [hU, Finset.mem_union] at hU'
              refine ⟨Finset.mem_sdiff.2 ⟨hU'.resolve_left hn, hn⟩, ?_⟩
              have := htA.2; simp only [hd] at this; omega
            · exact absurd (Finset.mem_filter.1 (hC htC)).2 hn
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_filter_add_card_filter_not (s := A ∪ C) (fun t => t ∈ Sp)
          rw [Finset.card_union_of_disjoint hdisj] at h2
          omega
        · have hsub : (Sp.filter fun v => hamming x v ≤ rs) ⊆ (A ∪ C).filter fun t => t ∈ Sp := by
            intro t ht
            rw [Finset.mem_filter] at ht ⊢
            refine ⟨Finset.mem_union_left _ ?_, ht.1⟩
            rw [hAdef, Finset.mem_filter, hU]
            exact ⟨Finset.mem_union_left _ ht.1, by simp only [hd]; omega⟩
          exact hA.trans (Finset.card_le_card hsub)
      · -- `C` contains all positive points at distance `r1`
        have hsub : (Sp.filter fun v => d v ≤ r1) ⊆ (A ∪ C).filter fun t => t ∈ Sp := by
          intro t ht
          rw [Finset.mem_filter] at ht ⊢
          refine ⟨?_, ht.1⟩
          rcases Nat.lt_or_ge (d t) r1 with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_union_left _ ht.1, h⟩)
          · exact Finset.mem_union_right _ (hC (Finset.mem_filter.2
              ⟨Finset.mem_filter.2 ⟨Finset.mem_union_left _ ht.1, by omega⟩, ht.1⟩))
        refine le_trans ?_ (Finset.card_le_card hsub)
        by_cases hr : rs ≤ r1
        · refine hA.trans (Finset.card_le_card ?_)
          intro t ht
          rw [Finset.mem_filter] at ht ⊢
          exact ⟨ht.1, by simp only [hd]; omega⟩
        · -- at least `2p+1` points within `r1`, at most `p` of them negative
          have hsub2 : (U.filter fun v => d v ≤ r1).filter (fun t => ¬ t ∈ Sp) ⊆
              (Sm \ Sp).filter fun v => hamming x v < rs := by
            intro t ht
            simp only [Finset.mem_filter, hU, Finset.mem_union, Finset.mem_sdiff] at ht ⊢
            refine ⟨⟨ht.1.1.resolve_left ht.2, ht.2⟩, ?_⟩
            have := ht.1.2; simp only [hd] at this; omega
          have heq : (U.filter fun v => d v ≤ r1).filter (fun t => t ∈ Sp) =
              Sp.filter fun v => d v ≤ r1 := by
            ext t; simp only [Finset.mem_filter, hU, Finset.mem_union]; tauto
          have h1 := Finset.card_le_card hsub2
          have h2 := Finset.card_filter_add_card_filter_not
            (s := U.filter fun v => d v ≤ r1) (fun t => t ∈ Sp)
          rw [heq] at h2
          omega
    · intro y hy z hz
      rw [Finset.mem_sdiff] at hz
      have hz2 : r1 ≤ d z := by
        by_contra h
        exact hz.2 (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hz.1, by omega⟩))
      have hy2 : d y ≤ r1 := by
        rcases Finset.mem_union.1 hy with h | h
        · exact (Finset.mem_filter.1 h).2.le
        · exact (Finset.mem_filter.1 (hCB h)).2.le
      exact hy2.trans hz2

end Proof
