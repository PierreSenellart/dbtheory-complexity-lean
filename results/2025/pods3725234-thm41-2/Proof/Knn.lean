import Spec

/-!
# Generic facts about the optimistic `k`-NN classifier `Spec.GKnn`

* `exists_knn`: some set of `k` examples is a set of `k` nearest neighbours;
* `gKnn_of_guard`: if every negative example has a positive "guard" strictly closer to `z`,
  injectively, then `z` is classified positively (for odd `k`);
* `not_gKnn_of_block`: if a block of at least `k/2` negative examples is strictly closer to `z`
  than every other example, then `z` is classified negatively;
* distance lemmas for the Hamming distance `Spec.gdist`.
-/

namespace ProofKnn

open Spec

variable {C E : Type}

/-- The Hamming distance as the cardinality of a `Finset`. -/
theorem gdist_eq_card [Fintype C] (z v : C → Bool) :
    gdist z v = (Finset.univ.filter fun j => z j ≠ v j).card := by
  classical
  unfold gdist
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Flipping one coordinate `i` where `z` is `false` from `true` to `false` strictly decreases
the distance to `z`. -/
theorem gdist_lt [Fintype C] (z a b : C → Bool) (i : C) (hb : b i = true) (ha : a i = false)
    (hz : z i = false) (h : ∀ j, j ≠ i → a j = b j) : gdist z a < gdist z b := by
  classical
  rw [gdist_eq_card, gdist_eq_card]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, ?_, ?_⟩
    · simp [hb, hz]
    · simp [ha, hz]
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases hji : j = i
    · subst hji
      simp [ha, hz] at hj
    · rwa [← h j hji]

/-- If `z` and `v` differ at most at `c`, the distance is at most `1`. -/
theorem gdist_le_one [Fintype C] (z v : C → Bool) (c : C) (h : ∀ j, z j ≠ v j → j = c) :
    gdist z v ≤ 1 := by
  classical
  rw [gdist_eq_card]
  calc _ ≤ ({c} : Finset C).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [h j hj]
    _ = 1 := Finset.card_singleton c

/-- If `z` and `v` differ at two distinct coordinates, the distance is at least `2`. -/
theorem two_le_gdist [Fintype C] (z v : C → Bool) (i j : C) (hij : i ≠ j) (hi : z i ≠ v i)
    (hj : z j ≠ v j) : 2 ≤ gdist z v := by
  classical
  rw [gdist_eq_card]
  calc 2 = ({i, j} : Finset C).card := (Finset.card_pair hij).symm
    _ ≤ _ := by
        apply Finset.card_le_card
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> simpa

/-- There is a set of `k` nearest examples. -/
theorem exists_knn [Fintype E] (d : E → ℕ) (k : ℕ) (hk : k ≤ Fintype.card E) :
    ∃ T : Finset E, T.card = k ∧ ∀ t ∈ T, ∀ w, w ∉ T → d t ≤ d w := by
  classical
  have hS : (Finset.univ.powersetCard k : Finset (Finset E)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨T, hTS, hmin⟩ := Finset.exists_min_image _ (fun T : Finset E => ∑ t ∈ T, d t) hS
  have hTc : T.card = k := (Finset.mem_powersetCard.mp hTS).2
  refine ⟨T, hTc, fun t ht w hw => ?_⟩
  by_contra hlt
  push Not at hlt
  have hwT : w ∉ T.erase t := fun h => hw (Finset.mem_of_mem_erase h)
  have hT' : insert w (T.erase t) ∈ (Finset.univ.powersetCard k : Finset (Finset E)) := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem hwT, Finset.card_erase_of_mem ht]
    have : 0 < T.card := Finset.card_pos.mpr ⟨t, ht⟩
    omega
  have h1 := hmin _ hT'
  rw [Finset.sum_insert hwT] at h1
  have h2 := Finset.add_sum_erase T d ht
  omega

open Classical in
/-- If every negative example has a positive guard strictly closer to `z`, injectively, then
`z` is classified positively. -/
theorem gKnn_of_guard (k : ℕ) (hk : Odd k) [Fintype E] (val : E → C → Bool) (isPos : E → Prop)
    (z : C → Bool) (hcard : k ≤ Fintype.card E) (g : E → E)
    (hg : ∀ n, ¬isPos n → isPos (g n) ∧ gdist z (val (g n)) < gdist z (val n))
    (hinj : ∀ n n', ¬isPos n → ¬isPos n' → g n = g n' → n = n') :
    GKnn k val isPos z := by
  obtain ⟨T, hTc, hT⟩ := exists_knn (fun e => gdist z (val e)) k hcard
  refine ⟨T, hTc, ?_, hT⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := T) isPos
  have hle : (T.filter fun e => ¬isPos e).card ≤ (T.filter isPos).card := by
    apply Finset.card_le_card_of_injOn g
    · intro n hn
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hn
      obtain ⟨hnT, hnp⟩ := hn
      have ⟨hp, hlt⟩ := hg n hnp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      refine ⟨?_, hp⟩
      by_contra hgT
      have := hT n hnT (g n) hgT
      omega
    · intro n hn n' hn' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hn hn'
      exact hinj n n' hn.2 hn'.2 h
  obtain ⟨j, rfl⟩ := hk
  omega

open Classical in
/-- If a block `N` of negative examples, of at least half of `k`, is strictly closer to `z`
than every other example, then `z` is classified negatively. -/
theorem not_gKnn_of_block (k : ℕ) (val : E → C → Bool) (isPos : E → Prop) (z : C → Bool)
    (N : Finset E) (hN : ∀ n ∈ N, ¬isPos n) (hk : k ≤ 2 * N.card)
    (hclose : ∀ n ∈ N, ∀ w, w ∉ N → gdist z (val n) < gdist z (val w)) :
    ¬GKnn k val isPos z := by
  rintro ⟨T, hTc, hp, hT⟩
  by_cases hsub : N ⊆ T
  · have h1 : T.filter isPos ⊆ T \ N := by
      intro e he
      rw [Finset.mem_filter] at he
      rw [Finset.mem_sdiff]
      exact ⟨he.1, fun hn => hN e hn he.2⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_sdiff_of_subset hsub] at h2
    omega
  · obtain ⟨n, hnN, hnT⟩ := Finset.not_subset.mp hsub
    have hTN : T ⊆ N := by
      intro t ht
      by_contra htN
      have := hT t ht n hnT
      have := hclose n hnN t htN
      omega
    have : T.filter isPos = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t ht
      exact hN t (hTN ht)
    rw [this] at hp
    simp at hp

end ProofKnn
