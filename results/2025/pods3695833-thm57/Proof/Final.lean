import Proof.Red9
import Proof.Efficient

/-!
# The reduction from Exact Cover, and the main theorem
-/

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The fixed part: the ultrametric `u` and the diversity function `δ`. -/
noncomputable def qq : Problem.Param where
  u := Proof.u
  δ := Proof.δ
  u_ultrametric := Proof.u_ultrametric
  δ_diversity := Proof.δ_diversity
  δ_monotone := Proof.δ_monotone
  δ_efficient := Proof.TM.δ_efficient

section Corr

variable {A : Type} [Language.setSystem.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

open Classical in
theorem ec_iff : (∃ G ⊆ FF A, ∀ e ∈ EE A, (G.filter (fun f => MM A e f)).card = 1) ↔ ExactCover A := by
  show _ ↔ ExactlyCoversOn (SSElem (A := A)) SSFam SSMem
  constructor
  · rintro ⟨G, hG, hc⟩
    refine ⟨fun a => ix a ∈ G, fun s hs => (mem_FF s).mp (hG hs), fun x hx => ?_, fun s s' hs hs' hne x hx hm => ?_⟩
    · have h1 := hc (ix x) ((mem_EE x).mpr hx)
      obtain ⟨f, hf⟩ := Finset.card_eq_one.mp h1
      have hf' : f ∈ G.filter (fun f => MM A (ix x) f) := by rw [hf]; simp
      rw [Finset.mem_filter] at hf'
      obtain ⟨a, b, h2, h3, hmem⟩ := hf'.2
      rw [ix_inj] at h2; subst h2
      refine ⟨b, show ix b ∈ G by rw [h3]; exact hf'.1, hmem⟩
    · have h1 := hc (ix x) ((mem_EE x).mpr hx)
      have hs1 : ix s ∈ G.filter (fun f => MM A (ix x) f) :=
        Finset.mem_filter.mpr ⟨hs, (MM_iff x s).mpr hm.1⟩
      have hs2 : ix s' ∈ G.filter (fun f => MM A (ix x) f) :=
        Finset.mem_filter.mpr ⟨hs', (MM_iff x s').mpr hm.2⟩
      have := Finset.card_le_one.mp h1.le _ hs1 _ hs2
      exact hne (ix_inj.mp this)
  · rintro ⟨GA, hF, hcov, hdis⟩
    refine ⟨(Finset.univ.filter GA).image ix, ?_, fun e he => ?_⟩
    · intro f hf
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨a, ha, rfl⟩ := hf
      exact (mem_FF a).mpr (hF a ha)
    · obtain ⟨x, hx, rfl⟩ := exists_of_EE he
      obtain ⟨s, hs, hm⟩ := hcov x hx
      rw [Finset.card_eq_one]
      refine ⟨ix s, ?_⟩
      ext f
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hma⟩
        rw [MM_iff] at hma
        by_contra hne
        exact hdis a s ha hs (fun h => hne (by rw [h])) x hx ⟨hma, hm⟩
      · rintro rfl
        exact ⟨⟨s, hs, rfl⟩, (MM_iff x s).mpr hm⟩

theorem correct_B : ExactCover A ↔ (wellFormed qq ⊓ problem qq) (B A) := by
  rw [DecisionProblem.min_holds]
  have hW : wellFormed qq (B A) := (realize_wfSentence qq (B A)).mpr wf_B
  rw [and_iff_right hW]
  show _ ↔ Spec.Holds (B A) qq
  unfold Spec.Holds
  rw [values_eq, numOf_eq, denOf_eq, kOf_eq_card, card_marks]
  have hk : 1 < kk (EE A) (FF A) (MM A) := by unfold kk; omega
  simp only [hk, true_and, ne_eq, one_ne_zero, not_false_eq_true, Nat.cast_one, div_one, Finset.coe_subset]
  rw [← ec_iff]
  have := main_iff (n := Fintype.card A) (Elems := EE A) (Fams := FF A) (Mem := MM A) card_pos' EE_lt FF_lt
  rw [← this]
  rfl

end Corr

/-- **The reduction**: Exact Cover reduces to the decision variant of
`DiversityExplicit[δ]`, on well-formed instances. -/
noncomputable def red : ExactCover ≤ʳᶠᵒ[≤] (Spec.wellFormed qq ⊓ Spec.problem qq) where
  Tag := Tg
  dim := 2
  toRelInterpretation := interp
  dom_nonempty := fun A _ _ _ _ => ⟨Tg.ps 0 0, fun _ => Classical.arbitrary A, by simp [interp, domF]⟩
  correct := fun A _ _ _ _ => by
    letI := Fintype.ofFinite A
    exact correct_B

end Proof.Red
