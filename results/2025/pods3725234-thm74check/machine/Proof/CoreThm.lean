import Proof.Core

open Finset

namespace ProofCore

variable {N Q h : ℕ} {Y : List (List Bool)}

theorem length_of_mem_negList {L : ℕ} (hY : EdgeVecs N Y) {v : List Bool}
    (hv : v ∈ negList Y h L) : v.length = N + h + L := by
  obtain ⟨y, hy, b, hb, rfl⟩ := mem_negList.1 hv
  obtain ⟨u, v, _, _, _, rfl⟩ := hY y hy
  simp [edgeVec, (mem_betas.1 hb).1]; omega

theorem length_of_mem_posList {L : ℕ} {v : List Bool} (hv : v ∈ posList N h L) :
    v.length = N + h + L := by
  rcases mem_posList.1 hv with rfl | ⟨i, _, _, rfl⟩ <;> simp [unitVec] <;> omega

theorem split3 (z : List Bool) (a b : ℕ) :
    z = z.take a ++ (z.drop a).take b ++ z.drop (a + b) := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

theorem not_knnPos_x (hh : 2 ≤ h) (hNQ : N ≤ 2 * Q) (hQN : Q + 2 ≤ N) (hY : EdgeVecs N Y)
    (hYne : Y ≠ []) :
    ¬ Problem.knnPos (2 * h - 1) (posList N h (2 * Q - N)).toFinset
      (negList Y h (2 * Q - N)).toFinset (List.replicate (N + h + (2 * Q - N)) false) := by
  intro hk
  rw [List.replicate_add, List.replicate_add] at hk
  have := (prop2 hh hNQ hY (by omega) hYne (by simp) (by simp) (by simp) hk).2.1
  rw [zerosN_replicate_false] at this
  omega

/-- Property (1) of the paper. -/
theorem prop1 (hh : 2 ≤ h) (hNQ : N ≤ 2 * Q) (hQN : Q + 2 ≤ N) (hY : EdgeVecs N Y)
    (hYne : Y ≠ []) {C : Finset ℕ} (hC : C ⊆ range N) (hCc : C.card = Q)
    (hcov : ∀ y ∈ Y, ∃ i ∈ C, y.getD i false = true) :
    Problem.knnPos (2 * h - 1) (posList N h (2 * Q - N)).toFinset
      (negList Y h (2 * Q - N)).toFinset
      ((vecOf N fun i => decide (i ∉ C)) ++ List.replicate h false
        ++ List.replicate (2 * Q - N) false) := by
  set L := 2 * Q - N with hL
  set w := vecOf N fun i => decide (i ∉ C) with hwdef
  have hw : w.length = N := length_vecOf _ _
  have hz : zerosN N w = Q := by rw [zerosN_vecOf hC, hCc]
  have hON := onesN_add_zerosN N w
  have hdisj := disjoint_pos_neg (h := h) (L := L) hY (by omega)
  have hpc := card_pos (N := N) (L := L) (by omega) (by omega : 1 ≤ h)
  obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil Y hYne
  obtain ⟨u0, v0, -, -, -, rfl⟩ := hY y0 hy0
  obtain ⟨A, hA, hAc, -⟩ := near_negs (h := h) (L := L) hy0 (w := w) (t := List.replicate L false)
    (by simp [hw, edgeVec]) (γ := List.replicate h false) (by simp)
  refine knnPos_of_le (by omega) hdisj hpc ((by omega : h - 1 ≤ A.card).trans
    (Finset.card_le_card hA)) ?_
  intro p hp n hn
  have hpd : Problem.hamming (w ++ List.replicate h false ++ List.replicate L false) p = Q + 1 := by
    rcases mem_posList.1 (List.mem_toFinset.1 hp) with rfl | ⟨i, _, hi, rfl⟩
    · rw [dist3 (by simp [hw]) (by simp [unitVec]), hamming_zeros hw,
        hamming_zeros_unitVec (by omega), hamming_zeros_ones]
      omega
    · rw [dist3 (by simp [hw]) (by simp [unitVec]), hamming_ones hw,
        hamming_zeros_unitVec hi, hamming_self]
      omega
  rw [hpd]
  obtain ⟨y, hy, b, hb, rfl⟩ := mem_negList.1 (List.mem_toFinset.1 hn)
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hY y hy
  have hbl := (mem_betas.1 hb).1
  rw [dist3 (by simp [hw, edgeVec]) (by simp [hbl]), hamming_zeros_ones]
  have hb1 := one_le_hamming_zeros (mem_betas.1 hb).2
  rw [hbl] at hb1
  have he := hamming_edgeVec hw hu hv huv
  obtain ⟨i, hiC, hi⟩ := hcov _ hy
  have hiN := Finset.mem_range.1 (hC hiC)
  have hwi : w.getD i false = false := by rw [hwdef, getD_vecOf hiN]; simpa using hiC
  rcases getD_edgeVec_eq_true hiN hi with rfl | rfl
  · rw [ite_eq_right (by rw [hwi]; decide)] at he
    split_ifs at he <;> omega
  · rw [ite_eq_right (by rw [hwi]; decide) (c := w.getD i false = true)] at he
    split_ifs at he <;> omega

theorem wellFormed (q : Problem.Param) (hk : q.1 = 2 * h - 1) (hh : 2 ≤ h) (hNQ : N ≤ 2 * Q)
    (hQN : Q + 2 ≤ N) (hY : EdgeVecs N Y) (hYne : Y ≠ []) :
    Problem.WellFormed q.1 (mainInst Y N Q h) := by
  refine ⟨by simp [mainInst]; omega, fun v hv => ?_, fun v hv => ?_, by simp [mainInst], ?_⟩
  · simp only [mainInst, List.mem_toFinset, List.length_replicate] at hv ⊢
    exact length_of_mem_posList hv
  · simp only [mainInst, List.mem_toFinset, List.length_replicate] at hv ⊢
    exact length_of_mem_negList hY hv
  · simp only [mainInst]
    rw [Finset.card_union_of_disjoint (disjoint_pos_neg hY (by omega)),
      card_pos (by omega) (by omega), hk]
    obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil Y hYne
    obtain ⟨u0, v0, -, -, -, rfl⟩ := hY y0 hy0
    obtain ⟨A, hA, hAc, -⟩ := near_negs (h := h) (L := 2 * Q - N) hy0 (w := List.replicate N false)
      (t := List.replicate (2 * Q - N) false) (by simp [edgeVec]) (γ := List.replicate h false) (by simp)
    have := Finset.card_le_card hA
    omega

/-- The core equivalence: the instance is a no-instance iff there is a cover of at most `Q`
positions. -/
theorem core (q : Problem.Param) (hk : q.1 = 2 * h - 1) (hh : 2 ≤ h) (hNQ : N ≤ 2 * Q)
    (hQN : Q + 2 ≤ N) (hY : EdgeVecs N Y) :
    ¬ Problem.IsYes q (mainInst Y N Q h) ↔
      ∃ C ⊆ range N, C.card ≤ Q ∧ ∀ y ∈ Y, ∃ i ∈ C, y.getD i false = true := by
  set L := 2 * Q - N with hL
  by_cases hYe : Y = []
  · subst hYe
    simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
    refine iff_of_true ?_ ⟨∅, Finset.empty_subset _, by simp⟩
    rintro ⟨⟨-, -, -, -, hcard⟩, -⟩
    simp only [mainInst, negList, List.flatMap_nil, List.toFinset_nil, Finset.union_empty] at hcard
    rw [card_pos (by omega) (by omega), hk] at hcard
    omega
  have hnx := not_knnPos_x hh hNQ hQN hY hYe
  constructor
  · intro hnot
    have hSR : ¬ Problem.IsSufficientReason q.1 (mainInst Y N Q h).pos (mainInst Y N Q h).neg
        (mainInst Y N Q h).x (mainInst Y N Q h).X :=
      fun hSR => hnot ⟨wellFormed q hk hh hNQ hQN hY hYe, hSR⟩
    simp only [Problem.IsSufficientReason, not_forall] at hSR
    obtain ⟨z, hzl, -, hiff⟩ := hSR
    simp only [mainInst, hk, List.length_replicate] at hiff hzl
    have hkz : Problem.knnPos (2 * h - 1) (posList N h L).toFinset (negList Y h L).toFinset z := by
      by_contra hkz
      exact hiff (iff_of_false hnx hkz)
    rw [split3 z N h] at hkz
    have hw : (z.take N).length = N := by simp [hzl]; omega
    obtain ⟨ha, hb, hc⟩ := prop2 hh hNQ hY (by omega) hYe hw (by simp [hzl]; omega)
      (by simp [hzl]) hkz
    set w := z.take N
    set C0 := (range N).filter fun i => w.getD i false = false with hC0
    have hC0N : C0 ⊆ range N := Finset.filter_subset _ _
    have hC0c : C0.card = zerosN N w := (zerosN_eq_card w).symm
    have hmemC0 : ∀ i, i < N → w.getD i false = false → i ∈ C0 := fun i hi hwi =>
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hwi⟩
    by_cases hcQ : zerosN N w ≤ Q
    · refine ⟨C0, hC0N, hC0c ▸ hcQ, fun y hy => ?_⟩
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := hY y hy
      rcases ha u v hy hu hv huv with h1 | h1
      · exact ⟨u, hmemC0 u hu h1, getD_edgeVec_left hu⟩
      · exact ⟨v, hmemC0 v hv h1, getD_edgeVec_right hv⟩
    · have hcQ1 : zerosN N w = Q + 1 := by omega
      obtain ⟨p, hp⟩ : C0.Nonempty := by rw [← Finset.card_pos]; omega
      refine ⟨C0.erase p, (Finset.erase_subset _ _).trans hC0N, ?_, fun y hy => ?_⟩
      · rw [Finset.card_erase_of_mem hp]; omega
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := hY y hy
      obtain ⟨h1, h2⟩ := hc hcQ1 u v hy hu hv huv
      by_cases hup : u = p
      · exact ⟨v, Finset.mem_erase.2 ⟨fun h => huv (hup.trans h.symm), hmemC0 v hv h2⟩,
          getD_edgeVec_right hv⟩
      · exact ⟨u, Finset.mem_erase.2 ⟨hup, hmemC0 u hu h1⟩, getD_edgeVec_left hu⟩
  · rintro ⟨C, hC, hCc, hcov⟩
    obtain ⟨C', hCC', hC'N, hC'c⟩ := Finset.exists_subsuperset_card_eq hC hCc
      (by rw [Finset.card_range]; omega)
    have hk' := prop1 hh hNQ hQN hY hYe hC'N hC'c (fun y hy => by
      obtain ⟨i, hi, hiy⟩ := hcov y hy
      exact ⟨i, hCC' hi, hiy⟩)
    rintro ⟨-, hSR⟩
    have := hSR ((vecOf N fun i => decide (i ∉ C')) ++ List.replicate h false
        ++ List.replicate (2 * Q - N) false) (by simp [mainInst]; omega) (by simp [mainInst])
    simp only [mainInst, hk] at this
    exact hnx (this.2 hk')

end ProofCore
