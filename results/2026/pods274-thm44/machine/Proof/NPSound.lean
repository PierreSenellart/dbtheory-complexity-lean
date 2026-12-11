import Proof.NPCommon

/-! # Soundness of the NP verifier -/

open Problem

namespace Proof

variable (Q : Query)

theorem isDatabaseFor_of_check {D : Database} {pD : List (List ℕ)}
    (hlen : pD.length = (sortedWords D).length)
    (hall : ∀ p ∈ (sortedWords D).zip pD, wfWord Q p.1 p.2 = true) : IsDatabaseFor Q D := by
  intro f hf
  have hmem : Spec.encFact f ∈ sortedWords D := (encFact_mem_sortedWords).2 hf
  obtain ⟨n, hn, hnf⟩ := List.getElem_of_mem hmem
  have hn' : n < ((sortedWords D).zip pD).length := by simp [hlen, hn]
  have hz := hall _ (List.getElem_mem hn')
  rw [List.getElem_zip] at hz
  simp only [hnf] at hz
  exact isFactFor_of_wfWord Q hz

theorem sound (q : Param) (I : Instance) (x : Wit)
    (h : checkRaw q.1 (rawView I, x) = true) : IsYes q I := by
  classical
  obtain ⟨pD, pDr, Wl⟩ := x
  simp only [checkRaw, checkDB, checkAsg, rawView, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨hl1, ha1⟩, hl2, ha2⟩, ⟨hnd, hlen⟩, hneed, hcost, hτ⟩ := h
  replace hl1 := of_decide_eq_true hl1
  replace hl2 := of_decide_eq_true hl2
  replace hcost := of_decide_eq_true hcost
  replace hτ := of_decide_eq_true hτ
  set Dw := sortedWords I.D
  set Drw := sortedWords I.Dr
  set F := Wl.flatMap (needed q.1)
  refine ⟨isDatabaseFor_of_check q.1 hl1 ha1, isDatabaseFor_of_check q.1 hl2 ha2, ?_⟩
  set D' := I.D ∪ I.Dr.filter (fun f => Spec.encFact f ∈ F)
  refine ⟨D', ⟨Finset.subset_union_left, ?_, ?_⟩, ?_⟩
  · exact Finset.union_subset_union (le_refl _) (Finset.filter_subset _ _)
  · -- the cost
    set Lf := F.filter (fun f => !decide (f ∈ Dw))
    have hsub : (D' \ I.D).map Spec.encFact ⊆ Lf.toFinset := by
      intro wd hwd
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.1 hwd
      rw [Finset.mem_sdiff] at hf
      have hf1 : f ∈ I.Dr.filter (fun f => Spec.encFact f ∈ F) := by
        rcases Finset.mem_union.1 hf.1 with h | h
        · exact absurd h hf.2
        · exact h
      rw [Finset.mem_filter] at hf1
      simp only [Lf, List.mem_toFinset, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨hf1.2, fun h => hf.2 ((encFact_mem_sortedWords).1 h)⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_map, ← toFinset_sortDedupBits,
      List.toFinset_card_of_nodup (nodup_sortDedupBits _)] at h1
    exact h1.trans hcost
  · -- the value
    refine hτ.trans ?_
    have hinj : Set.InjOn (asg q.1) {w | w ∈ Wl} := fun w hw w' hw' h =>
      asg_injOn q.1 (hlen w hw) (hlen w' hw') h
    have hsat : asg q.1 '' {w | w ∈ Wl} ⊆ {w | IsSatisfyingAssignment q.1 D' w} := by
      rintro _ ⟨w, hw, rfl⟩
      refine isSatisfyingAssignment_asg q.1 w fun j => ?_
      have hm := encFact_restrict_mem_needed q.1 w j
      rcases hneed w hw _ hm with h | h
      · exact Finset.mem_union_left _ ((encFact_mem_sortedWords).1 (of_decide_eq_true h))
      · refine Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨(encFact_mem_sortedWords).1 (of_decide_eq_true h), ?_⟩)
        exact List.mem_flatMap.2 ⟨w, hw, hm⟩
    calc Wl.length = ({w | w ∈ Wl} : Set (List ℕ)).ncard := by
          rw [← List.coe_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
      _ = (asg q.1 '' {w | w ∈ Wl}).ncard := hinj.ncard_image.symm
      _ ≤ bagSetValue q.1 D' := Set.ncard_le_ncard hsat (finite_satisfying _ _)

end Proof
