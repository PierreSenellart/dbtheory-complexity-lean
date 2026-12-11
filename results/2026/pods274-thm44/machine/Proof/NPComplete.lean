import Proof.NPWitness

/-! # Completeness of the NP verifier -/

open Problem Turing.MultiTapeTM

namespace Proof

theorem mem_zip_map_self {α β : Type} {l : List α} {g : α → β} {p : α × β}
    (h : p ∈ l.zip (l.map g)) : p.1 ∈ l ∧ p.2 = g p.1 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.mem_cons_self .., rfl⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

/-- The size bound on witnesses, as a function of the encoded instance length `L`. -/
def witBound (K m L : ℕ) : ℕ :=
  4 * L * (2 * (K * (2 * L + 1)) + 1) + L ^ m * (2 * (K * (2 * L + 1)) + 1) + 2

theorem complete (q : Param) (I : Instance) (h : IsYes q I) :
    ∃ x : Wit, checkRaw q.1 (rawView I, x) = true ∧
      (encWit x).length ≤ witBound (VL q.1).length q.1.atoms.length (Spec.enc I).length := by
  classical
  obtain ⟨hD, hDr, D', ⟨h1, h2, h3⟩, hτ⟩ := h
  set Q := q.1
  have hfin := finite_satisfying Q D'
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := hfin.toFinset) (n := I.τ)
    (by rw [← Set.ncard_coe_finset, hfin.coe_toFinset]; exact hτ)
  have hT' : ∀ g ∈ T, IsSatisfyingAssignment Q D' g := fun g hg => by
    simpa using hT hg
  set φ : Finset (ℕ × ℕ) → List ℕ := fun g => (VL Q).map (lk g)
  have hasg : ∀ g ∈ T, asg Q (φ g) = g := by
    intro g hg
    rw [asg, eq_graphOf_lk (hT' g hg).1]
    refine graphOf_congr fun v hv => ?_
    simp only [gw, φ]
    rw [getD_map_idxOf ((mem_VL Q).2 hv)]
    rw [← eq_graphOf_lk (hT' g hg).1]
  set Wl := T.toList.map φ
  have hWl : ∀ w ∈ Wl, ∃ g ∈ T, w = φ g := by
    intro w hw
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hw
    exact ⟨g, Finset.mem_toList.1 hg, rfl⟩
  have hneedD' : ∀ w ∈ Wl, ∀ wd ∈ needed Q w, ∃ f ∈ D', wd = Spec.encFact f := by
    intro w hw wd hwd
    obtain ⟨g, hg, rfl⟩ := hWl w hw
    obtain ⟨j, rfl⟩ := (mem_needed Q).1 hwd
    rw [hasg g hg]
    exact ⟨_, (hT' g hg).2 j, rfl⟩
  set pD := (sortedWords I.D).map (valsOf Q I.D)
  set pDr := (sortedWords I.Dr).map (valsOf Q I.Dr)
  refine ⟨(pD, pDr, Wl), ?_, ?_⟩
  · simp only [checkRaw, checkDB, checkAsg, rawView, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true]
    refine ⟨⟨⟨decide_eq_true (by simp [pD]), ?_⟩, decide_eq_true (by simp [pDr]), ?_⟩,
      ⟨decide_eq_true ?_, ?_⟩, ?_, decide_eq_true ?_, decide_eq_true ?_⟩
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_zip_map_self hp
      rw [hp2]; exact wfWord_valsOf Q hD hp1
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_zip_map_self hp
      rw [hp2]; exact wfWord_valsOf Q hDr hp1
    · refine List.Nodup.map_on (fun g hg g' hg' he => ?_) (Finset.nodup_toList T)
      rw [← hasg g (Finset.mem_toList.1 hg), ← hasg g' (Finset.mem_toList.1 hg')]
      exact congrArg (asg Q) he
    · intro w hw
      obtain ⟨g, -, rfl⟩ := hWl w hw
      exact decide_eq_true (by simp [φ])
    · intro w hw wd hwd
      obtain ⟨f, hf, rfl⟩ := hneedD' w hw wd hwd
      rcases Finset.mem_union.1 (h2 hf) with h | h
      · exact Or.inl (decide_eq_true ((encFact_mem_sortedWords).2 h))
      · exact Or.inr (decide_eq_true ((encFact_mem_sortedWords).2 h))
    · set Lf := (Wl.flatMap (needed Q)).filter (fun f => !decide (f ∈ sortedWords I.D))
      have hsub : Lf.toFinset ⊆ (D' \ I.D).map Spec.encFact := by
        intro wd hwd
        simp only [Lf, List.mem_toFinset, List.mem_filter, List.mem_flatMap, Bool.not_eq_true',
          decide_eq_false_iff_not] at hwd
        obtain ⟨⟨w, hw, hwd⟩, hnot⟩ := hwd
        obtain ⟨f, hf, rfl⟩ := hneedD' w hw wd hwd
        exact Finset.mem_map.2 ⟨f, Finset.mem_sdiff.2 ⟨hf, fun h =>
          hnot ((encFact_mem_sortedWords).2 h)⟩, rfl⟩
      rw [← List.toFinset_card_of_nodup (nodup_sortDedupBits _), toFinset_sortDedupBits]
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_map]; exact h3)
    · simp [Wl, hTc]
  · set L := (Spec.enc I).length
    set K := (VL Q).length
    set B := 2 * (K * (2 * L + 1)) + 1
    have hLD := length_encDatabase_le_enc I
    have hvals : ∀ vals : List ℕ, (∀ u ∈ vals, (encNat u).length ≤ L) → vals.length ≤ K →
        (encList encNat vals).length ≤ K * (2 * L + 1) := fun vals hv hl =>
      (length_encList_le encNat vals hv).trans (Nat.mul_le_mul_right _ hl)
    have hDB : ∀ (D : Database), (Spec.encDatabase D).length ≤ L → IsDatabaseFor Q D →
        (encLL ((sortedWords D).map (valsOf Q D))).length ≤ L * B := by
      intro D hDL hDD
      refine (length_encList_le (encList encNat) _ (b := K * (2 * L + 1)) fun vals hv => ?_).trans ?_
      · obtain ⟨wd, -, rfl⟩ := List.mem_map.1 hv
        refine hvals _ (fun u hu => ?_) (length_valsOf_le Q D wd)
        obtain ⟨f, hf, v, hp⟩ := mem_valsOf Q hDD hu
        exact (length_encNat_le_of_mem hf hp).trans hDL
      · rw [List.length_map, length_sortedWords]
        exact Nat.mul_le_mul_right _ ((card_le_length_encDatabase D).trans hDL)
    have hpD : (encLL pD).length ≤ L * B := hDB I.D (by omega) hD
    have hpDr : (encLL pDr).length ≤ L * B := hDB I.Dr (by omega) hDr
    have hWlen : Wl.length ≤ L ^ Q.atoms.length := by
      have hc : T.card ≤ hfin.toFinset.card := Finset.card_le_card hT
      rw [show hfin.toFinset.card = {w | IsSatisfyingAssignment Q D' w}.ncard by
        rw [← Set.ncard_coe_finset, hfin.coe_toFinset]] at hc
      have hS := ncard_satisfying_le Q h2
      have hU : (I.D ∪ I.Dr).card ≤ L :=
        (Finset.card_union_le _ _).trans (by
          have := card_le_length_encDatabase I.D
          have := card_le_length_encDatabase I.Dr
          omega)
      simp only [Wl, List.length_map, Finset.length_toList, hTc]
      rw [← hTc]
      exact hc.trans (hS.trans (Nat.pow_le_pow_left hU _))
    have hpW : (encLL Wl).length ≤ L ^ Q.atoms.length * B := by
      refine (length_encList_le (encList encNat) _ (b := K * (2 * L + 1)) fun w hw => ?_).trans
        (Nat.mul_le_mul_right _ hWlen)
      obtain ⟨g, hg, rfl⟩ := hWl w hw
      refine hvals _ (fun u hu => ?_) (by simp [φ, K])
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      have hp := lk_mem_of_isTupleOver (hT' g hg).1 ((mem_VL Q).1 hv)
      obtain ⟨f, hf, hpf⟩ := Finset.mem_biUnion.1 (subset_of_isSatisfyingAssignment (hT' g hg) hp)
      rcases Finset.mem_union.1 (h2 hf) with hf' | hf'
      · exact (length_encNat_le_of_mem hf' hpf).trans (by omega)
      · exact (length_encNat_le_of_mem hf' hpf).trans (by omega)
    change (encPair encLL (encPair encLL encLL) (pD, pDr, Wl)).length ≤ _
    rw [length_encPair, length_encPair]
    simp only
    unfold witBound
    have e : 4 * L * B = 2 * (L * B) + 2 * (L * B) := by ring
    rw [e]
    change _ ≤ 2 * (L * B) + 2 * (L * B) + L ^ Q.atoms.length * B + 2
    omega

end Proof
