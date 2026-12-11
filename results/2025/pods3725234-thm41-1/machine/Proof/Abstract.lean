import Problem

/-!
# Generic facts about the optimistic `k`-NN classifier

* `exists_nearest`: there is always a set of `k` nearest neighbours.
* `classifies_of_guard`: if every negative example has a strictly closer positive "guard",
  the guards being distinct (witnessed by a left inverse `h`), the point is classified positively.
* `not_classifies`: if `(k+1)/2` examples outside `S⁺` are strictly closer than every positive
  example, the point is classified negatively.
-/

namespace Proof

open Problem

/-- The `p`-th power of the `ℓ_p` distance, as a sum. -/
noncomputable def dsum (p n : ℕ) (y : Fin n → ℝ) (v : List ℚ) : ℝ :=
  ∑ i, |y i - toVec n v i| ^ p

theorem dsum_nonneg (p n : ℕ) (y : Fin n → ℝ) (v : List ℚ) : 0 ≤ dsum p n y v :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _

theorem lpDist_le_iff {p n : ℕ} (hp : 0 < p) (y : Fin n → ℝ) (a c : List ℚ) :
    lpDist p n y (toVec n a) ≤ lpDist p n y (toVec n c) ↔ dsum p n y a ≤ dsum p n y c := by
  unfold lpDist
  exact Real.rpow_le_rpow_iff (dsum_nonneg p n y a) (dsum_nonneg p n y c)
    (by have : (0:ℝ) < p := by exact_mod_cast hp
        positivity)

theorem exists_nearest {α : Type*} [DecidableEq α] (U : Finset α) (d : α → ℝ) (k : ℕ)
    (hk : k ≤ U.card) :
    ∃ T ⊆ U, T.card = k ∧ ∀ a ∈ T, ∀ c ∈ U \ T, d a ≤ d c := by
  have hne : (U.powersetCard k).Nonempty := Finset.powersetCard_nonempty.2 hk
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image _ (fun T => ∑ a ∈ T, d a) hne
  rw [Finset.mem_powersetCard] at hT
  refine ⟨T, hT.1, hT.2, fun a ha c hc => ?_⟩
  by_contra hlt
  push Not at hlt
  rw [Finset.mem_sdiff] at hc
  set T' := insert c (T.erase a) with hT'
  have hT'mem : T' ∈ U.powersetCard k := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [hT', Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hc.1
      · exact hT.1 (Finset.mem_of_mem_erase hx)
    · rw [hT', Finset.card_insert_of_notMem (fun h => hc.2 (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem ha, hT.2]
      have : 1 ≤ k := hT.2 ▸ Finset.card_pos.2 ⟨a, ha⟩
      omega
  have h1 := hmin T' hT'mem
  rw [hT', Finset.sum_insert (fun h => hc.2 (Finset.mem_of_mem_erase h))] at h1
  have h2 := Finset.add_sum_erase T d ha
  linarith

theorem classifies_of_guard {k : ℕ} (hk : Odd k) (Spos Sneg : Finset (List ℚ))
    (hU : k ≤ (Spos ∪ Sneg).card) (d : List ℚ → ℝ) (h : List ℚ → List ℚ)
    (hg : ∀ c ∈ Sneg, ∃ c' ∈ Spos, h c' = c ∧ d c' < d c) :
    ∃ T ⊆ Spos ∪ Sneg, T.card = k ∧ k < 2 * (T.filter (· ∈ Spos)).card ∧
      ∀ a ∈ T, ∀ c ∈ (Spos ∪ Sneg) \ T, d a ≤ d c := by
  classical
  obtain ⟨T, hTU, hTk, hnear⟩ := exists_nearest (Spos ∪ Sneg) d k hU
  refine ⟨T, hTU, hTk, ?_, hnear⟩
  let g : List ℚ → List ℚ := fun c => if hc : c ∈ Sneg then (hg c hc).choose else c
  have hB : (T.filter (fun c => ¬ c ∈ Spos)).card ≤ (T.filter (· ∈ Spos)).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro c hc
      rw [Finset.mem_coe, Finset.mem_filter] at hc
      have hcneg : c ∈ Sneg := by
        rcases Finset.mem_union.1 (hTU hc.1) with h' | h'
        · exact absurd h' hc.2
        · exact h'
      have hspec := (hg c hcneg).choose_spec
      have hgc : g c = (hg c hcneg).choose := by simp [g, hcneg]
      rw [Finset.mem_coe, Finset.mem_filter, hgc]
      refine ⟨?_, hspec.1⟩
      by_contra hnot
      have := hnear c hc.1 _ (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hspec.1, hnot⟩)
      linarith [hspec.2.2]
    · intro c hc c' hc' heq
      rw [Finset.mem_coe, Finset.mem_filter] at hc hc'
      have hcneg : c ∈ Sneg := by
        rcases Finset.mem_union.1 (hTU hc.1) with h' | h'
        · exact absurd h' hc.2
        · exact h'
      have hcneg' : c' ∈ Sneg := by
        rcases Finset.mem_union.1 (hTU hc'.1) with h' | h'
        · exact absurd h' hc'.2
        · exact h'
      have e1 : h (g c) = c := by
        rw [show g c = (hg c hcneg).choose from by simp [g, hcneg]]; exact (hg c hcneg).choose_spec.2.1
      have e2 : h (g c') = c' := by
        rw [show g c' = (hg c' hcneg').choose from by simp [g, hcneg']]
        exact (hg c' hcneg').choose_spec.2.1
      rw [← e1, ← e2, heq]
  have hsum := Finset.card_filter_add_card_filter_not (s := T) (p := fun c => c ∈ Spos)
  obtain ⟨m, hm⟩ := hk
  omega

theorem not_classifies {k : ℕ} (hk : Odd k) (Spos Sneg : Finset (List ℚ)) (d : List ℚ → ℝ)
    (N : Finset (List ℚ)) (hNU : N ⊆ Spos ∪ Sneg) (hN : (k + 1) / 2 ≤ N.card)
    (hd : ∀ a ∈ N, ∀ b ∈ Spos, d a < d b) :
    ¬ ∃ T ⊆ Spos ∪ Sneg, T.card = k ∧ k < 2 * (T.filter (· ∈ Spos)).card ∧
      ∀ a ∈ T, ∀ c ∈ (Spos ∪ Sneg) \ T, d a ≤ d c := by
  classical
  rintro ⟨T, hTU, hTk, hmaj, hnear⟩
  obtain ⟨m, hm⟩ := hk
  by_cases hsub : N ⊆ T
  · have hdisj : Disjoint N (T.filter (· ∈ Spos)) := by
      rw [Finset.disjoint_left]
      intro a ha ha'
      have := hd a ha a (Finset.mem_filter.1 ha').2
      exact lt_irrefl _ this
    have hle : (N ∪ T.filter (· ∈ Spos)).card ≤ T.card :=
      Finset.card_le_card (Finset.union_subset hsub (Finset.filter_subset _ _))
    rw [Finset.card_union_of_disjoint hdisj] at hle
    have : (k + 1) / 2 = m + 1 := by omega
    omega
  · obtain ⟨a, haN, haT⟩ := Finset.not_subset.1 hsub
    have hpos : (T.filter (· ∈ Spos)).Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨b, hb⟩ := hpos
    rw [Finset.mem_filter] at hb
    have h1 := hnear b hb.1 a (Finset.mem_sdiff.2 ⟨hNU haN, haT⟩)
    have h2 := hd a haN b hb.2
    linarith

/-- `classifiesPositive` in terms of `dsum`. -/
theorem classifiesPositive_iff {k p n : ℕ} (hp : 0 < p) (Spos Sneg : Finset (List ℚ))
    (y : Fin n → ℝ) :
    classifiesPositive k p n Spos Sneg y ↔
      ∃ T ⊆ Spos ∪ Sneg, T.card = k ∧ k < 2 * (T.filter (· ∈ Spos)).card ∧
        ∀ a ∈ T, ∀ c ∈ (Spos ∪ Sneg) \ T, dsum p n y a ≤ dsum p n y c := by
  unfold classifiesPositive
  simp only [lpDist_le_iff hp]

end Proof
