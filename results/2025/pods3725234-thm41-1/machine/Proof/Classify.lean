import Proof.Geometry

namespace Proof.Red

open Problem

section
variable {k p n : ℕ} {L : List ℕ} {E : List (ℕ × ℕ)}

theorem classifies_pos (hk : Odd k) (hp : 0 < p) (hn : n = L.length)
    (hEL : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L ∧ e.1 ≠ e.2) (S : Finset ℕ)
    (hcov : ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S) (hU : k ≤ (Spos k L E ∪ Sneg k L E).card)
    (z : Fin n → ℝ) (hz : ∀ i : Fin n, L.getD i 0 ∈ S → z i = 0) :
    classifiesPositive k p n (Spos k L E) (Sneg k L E) z := by
  rw [classifiesPositive_iff hp]
  refine classifies_of_guard hk _ _ hU (dsum p n z) lift ?_
  intro c hc
  obtain ⟨e, he, ε, hε, rfl⟩ := mem_Sneg.1 hc
  have hεb := mem_eps hε
  rcases hcov e he with h1 | h2
  · refine ⟨posVec L e.1 e.2 ε, mem_Spos.2 ⟨e, he, ε, hε, Or.inl rfl⟩, ?_, ?_⟩
    · rw [lift_posVec hεb]; rfl
    · exact dsum_posVec_lt hp hn (hEL e he).1 hεb z (fun i hi => hz i (hi ▸ h1))
  · have hsymm : negVec L e ε = L.map (fun w => if w = e.2 ∨ w = e.1 then 1 + ε else 0) := by
      unfold negVec
      refine List.map_congr_left (fun w _ => ?_)
      simp only [or_comm]
    refine ⟨posVec L e.2 e.1 ε, mem_Spos.2 ⟨e, he, ε, hε, Or.inr rfl⟩, ?_, ?_⟩
    · rw [lift_posVec hεb, hsymm]
    · rw [hsymm]
      exact dsum_posVec_lt hp hn (hEL e he).2.1 hεb z (fun i hi => hz i (hi ▸ h2))

theorem sep (hp : 0 < p) (hL : L.Nodup) (hn : n = L.length)
    (hEL : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L ∧ e.1 ≠ e.2) {e : ℕ × ℕ} (he : e ∈ E) :
    ∀ a ∈ ((eps k).map (negVec L e)).toFinset, ∀ b ∈ Spos k L E,
      dsum p n (toVec n (negVec L e (1 / 4))) a < dsum p n (toVec n (negVec L e (1 / 4))) b := by
  intro a ha b hb
  obtain ⟨ε, hε, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
  obtain ⟨e', -, ε', hε', hb'⟩ := mem_Spos.1 hb
  have h1 := dsum_neg_le hp hL hn e (mem_eps hε)
  have h2 : 1 ≤ dsum p n (toVec n (negVec L e (1 / 4))) b := by
    rcases hb' with rfl | rfl
    · exact one_le_dsum_pos hp hn (hEL e he) _ _ (mem_eps hε')
    · exact one_le_dsum_pos hp hn (hEL e he) _ _ (mem_eps hε')
  linarith

theorem card_N (hEL : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L ∧ e.1 ≠ e.2) {e : ℕ × ℕ} (he : e ∈ E) :
    ((eps k).map (negVec L e)).toFinset.card = (k + 1) / 2 := by
  rw [List.toFinset_card_of_nodup ((eps_nodup k).map (negVec_inj (hEL e he).1)), List.length_map,
    length_eps]

theorem N_sub {e : ℕ × ℕ} (he : e ∈ E) :
    ((eps k).map (negVec L e)).toFinset ⊆ Sneg k L E := by
  intro a ha
  obtain ⟨ε, hε, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
  exact mem_Sneg.2 ⟨e, he, ε, hε, rfl⟩

theorem not_classifies_neg (hk : Odd k) (hp : 0 < p) (hL : L.Nodup) (hn : n = L.length)
    (hEL : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L ∧ e.1 ≠ e.2) {e : ℕ × ℕ} (he : e ∈ E) :
    ¬ classifiesPositive k p n (Spos k L E) (Sneg k L E) (toVec n (negVec L e (1 / 4))) := by
  rw [classifiesPositive_iff hp]
  exact not_classifies hk _ _ _ _ ((N_sub he).trans Finset.subset_union_right)
    (card_N hEL he).ge (sep hp hL hn hEL he)

theorem k_le_card (hk : Odd k) (hp : 0 < p) (hL : L.Nodup) (hn : n = L.length)
    (hEL : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L ∧ e.1 ≠ e.2) {e : ℕ × ℕ} (he : e ∈ E) :
    k ≤ (Spos k L E ∪ Sneg k L E).card := by
  classical
  set N := ((eps k).map (negVec L e)).toFinset
  set P := ((eps k).map (posVec L e.1 e.2)).toFinset
  have hP : P.card = (k + 1) / 2 := by
    rw [List.toFinset_card_of_nodup ((eps_nodup k).map (posVec_inj (hEL e he).1)),
      List.length_map, length_eps]
  have hPsub : P ⊆ Spos k L E := by
    intro a ha
    obtain ⟨ε, hε, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    exact mem_Spos.2 ⟨e, he, ε, hε, Or.inl rfl⟩
  have hdisj : Disjoint N P := by
    rw [Finset.disjoint_left]
    intro a ha haP
    have := sep (p := p) hp hL hn hEL he a ha a (hPsub haP)
    exact lt_irrefl _ this
  have hsub : N ∪ P ⊆ Spos k L E ∪ Sneg k L E :=
    Finset.union_subset ((N_sub he).trans Finset.subset_union_right)
      (hPsub.trans Finset.subset_union_left)
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, card_N hEL he, hP] at this
  obtain ⟨m, rfl⟩ := hk
  omega

end

end Proof.Red
