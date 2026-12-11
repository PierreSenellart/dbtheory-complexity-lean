import Proof.UpChar2

/-!
# The `∃∀` characterization of the yes-instances
-/

namespace Up

open Problem Turing.MultiTapeTM Spec

lemma sdCard_le (A B : List Atom) : sdCard A B ≤ A.length + B.length := by
  unfold sdCard
  have := List.length_filter_le (fun f => !B.contains f) A
  have := List.length_filter_le (fun f => !A.contains f) B
  omega

lemma length_le_of_subset_body {C l : List Atom} (hC : C.Nodup) (h : C ⊆ l) :
    C.length ≤ (encList encAtom l).length :=
  (length_le_encList' encAtom C).trans (encList_le_of_subset encAtom hC h)

theorem char (x : Instance) : IsYes x ↔ WellFormed x ∧
    SpecCandidate x.query x.pos x.neg x.candidate ∧
    ∃ w : W1, (encW1 w).length ≤ N1 x ∧ Good1 x w ∧
      ∀ u : W2, (encW2 u).length ≤ N2 x → Good2 x w u := by
  classical
  constructor
  · rintro ⟨hwf, hspec, hno⟩
    have ⟨_, hqn, _, hcn, hlen, _, _⟩ := hwf
    have hmem := editDist_mem hqn hcn hlen
    obtain ⟨C₁, C₂, σ, h₁, h₂, hσh, hval, hσb⟩ := realize x.query x.candidate hmem
    set V := varsL C₂.toList ++ x.candidate.head
    set π := graph σ V
    have hlk : ∀ v ∈ V, lk π v = σ v := fun v hv => lk_graph σ hv
    have hmapL : C₂.toList.map (mapL π) = C₂.toList.map (Atom.map σ) := by
      refine List.map_congr_left fun f hf => ?_
      rw [mapL_eq]
      exact Atom.map_congr fun v hv => hlk v (List.mem_append_left _ (mem_varsL.2 ⟨f, hf, hv⟩))
    have hnd : (C₂.toList.map (Atom.map σ)).Nodup :=
      (Finset.nodup_toList _).map (Atom.map_injective σ.injective)
    have hvalw : valL C₁.toList C₂.toList π = editDist x.query x.candidate := by
      rw [valL, hmapL, sdCard_eq (Finset.nodup_toList _) hnd, hval]
      congr 2
      · simp
      · ext f; simp
    refine ⟨hwf, hspec, (C₁.toList, C₂.toList, π), bound1 x C₁ C₂ σ h₁.1 h₂.1 hσb, ?_, ?_⟩
    · refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_, ?_, ?_⟩
      · rw [coreOfL_iff]; simpa [CQ.canonFacts] using h₁
      · rw [coreOfL_iff]; simpa [CQ.canonFacts] using h₂
      · simp only [validRen, Bool.and_eq_true, beq_iff_eq]
        refine ⟨injOnCheck_iff.2 fun u hu w hw e => ?_, ?_⟩
        · rw [hlk u hu, hlk w hw] at e; exact σ.injective e
        · rw [← hσh]
          exact List.map_congr_left fun v hv => hlk v (List.mem_append_right _ hv)
    · rintro ⟨D₁, D₂⟩ - hn1 hn2 hsp hc1 hc2
      show valL C₁.toList C₂.toList π ≤ sdCard D₁ D₂
      rw [hvalw]
      set r : CQ := ⟨x.query.head, D₂⟩
      have hle1 : editDist x.query r ≤ sdCard D₁ D₂ := by
        apply editDist_le
        refine ⟨D₁.toFinset, D₂.toFinset, 1, coreOfL_iff.1 hc1, ?_, by simp [r], ?_⟩
        · refine ⟨by simp [r, CQ.canonFacts], hc2, ⟨id, ?_⟩, ⟨id, ?_⟩⟩ <;>
            exact IsHom.id_of_subset (by simp [r, CQ.canonFacts])
        · rw [sdCard_eq hn1 hn2]
          have : D₂.toFinset.image (Atom.map (1 : Equiv.Perm ℕ)) = D₂.toFinset :=
            image_map_eq_self (fun _ _ _ _ => rfl)
          rw [this]
      have hle2 : editDist x.query x.candidate ≤ editDist x.query r := by
        by_contra hlt
        exact hno ⟨r, hsp, by simp only [EditPrec, EditPreceq]; omega⟩
      omega
  · rintro ⟨hwf, hspec, ⟨C₁, C₂, π⟩, -, hg1, hall⟩
    refine ⟨hwf, hspec, ?_⟩
    rintro ⟨r, hr, hprec⟩
    have hqn := hwf.2.1
    have hv : editDist x.query x.candidate ≤ valL C₁ C₂ π := editDist_le (valL_mem hg1)
    have hlt : editDist x.query r < editDist x.query x.candidate := by
      simp only [EditPrec, EditPreceq] at hprec; omega
    have hmem := editDist_mem hqn hr.1.2.1 hr.1.1
    obtain ⟨D₁, D₂, σ, hD₁, hD₂, hσh, hval, hσb⟩ := realize x.query r hmem
    -- the size of the renamed core
    have hC1len : C₁.length ≤ (enc x).length :=
      (length_le_of_subset_body hg1.1 (fun f hf => hg1.2.2.1.1 f hf)).trans
        (length_le_enc_query_body x)
    have hC2len : C₂.length ≤ (enc x).length :=
      (length_le_of_subset_body hg1.2.1 (fun f hf => hg1.2.2.2.1.1 f hf)).trans
        (length_le_enc_cand_body x)
    have hvalle : valL C₁ C₂ π ≤ 2 * (enc x).length := by
      have := sdCard_le C₁ (C₂.map (mapL π))
      simp only [List.length_map] at this
      unfold valL; omega
    have hD1card : D₁.card ≤ (enc x).length := by
      have : D₁.toList.length ≤ (enc x).length :=
        (length_le_of_subset_body (Finset.nodup_toList _) (fun f hf => by
          simpa [CQ.canonFacts] using hD₁.1 (Finset.mem_toList.1 hf))).trans
          (length_le_enc_query_body x)
      simpa using this
    have hD2card : D₂.card ≤ 3 * (enc x).length := by
      have h1 : (D₂.image (Atom.map σ)).card = D₂.card := card_image_map_perm σ D₂
      have h2 : (D₂.image (Atom.map σ)).card ≤ D₁.card + (symmDiffAtoms D₁ (D₂.image (Atom.map σ))).card := by
        calc (D₂.image (Atom.map σ)).card ≤ (D₁ ∪ (D₂.image (Atom.map σ) \ D₁)).card :=
              Finset.card_le_card (by intro f hf; by_cases h : f ∈ D₁ <;> simp [h, hf])
          _ ≤ D₁.card + (D₂.image (Atom.map σ) \ D₁).card := Finset.card_union_le _ _
          _ ≤ D₁.card + (symmDiffAtoms D₁ (D₂.image (Atom.map σ))).card := by
              gcongr
              exact Finset.subset_union_right
      omega
    have hb := bound2 x hr.1 D₁ D₂ σ hD₁.1 hD₂.1 hD2card hσb
    have hgood := hall (D₁.toList, (D₂.image (Atom.map σ)).toList) hb (Finset.nodup_toList _)
      (Finset.nodup_toList _) (spec_transfer hqn hr hD₂ hσh)
      (by rw [coreOfL_iff]; simpa [CQ.canonFacts] using hD₁)
      (by
        simp only [Finset.toList_toFinset]
        have := isCore_image σ hD₂.2.1
        rwa [hσh] at this)
    simp only at hgood
    rw [sdCard_eq (Finset.nodup_toList _) (Finset.nodup_toList _)] at hgood
    simp only [Finset.toList_toFinset] at hgood
    omega

end Up
