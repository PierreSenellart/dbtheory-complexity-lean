import Proof.Abstract

/-!
# Boolean instances

When the query example has no facts and no example has a tuple, and there is exactly one
positive example `P`, a yes-instance is a set of at most `d` facts of `P` that maps to no
negative example: size-bounded fitting existence, as in the paper's lower bound.
-/

namespace EDF
open Problem Spec FirstOrder Language

variable {B : Type} [L.Structure B]

theorem repTupB_nil_iff {e : B} (h : ∀ n w, ¬ EFTup e n w) {t : List B} :
    RepTupB e t ↔ t = [] := by
  have hnil : RepTupB e [] := ⟨fun i w hi => by simp at hi, fun n w hw => absurd hw (h n w)⟩
  exact ⟨fun ht => repTupB_unique ht hnil, fun ht => ht ▸ hnil⟩

open Classical in
theorem absYes_boolean [Finite B] (q0 P : B) (hq0 : EFEx q0 ∧ EFQuery q0)
    (hq0u : ∀ e, EFEx e → EFQuery e → e = q0) (hnotup : ∀ e n w, ¬ EFTup (e : B) n w)
    (hq0f : FactsB q0 = ∅) (hP : IsPosB P) (hPu : ∀ e, IsPosB e → e = P) :
    AbsYes B ↔ ∃ S : Finset (GAtom B), ↑S ⊆ FactsB P ∧ S.card ≤ boundB B ∧
      ∀ e : B, IsNegB e → ¬ GHomTo (↑S : Set (GAtom B)) [] (FactsB e) [] := by
  have : Nonempty B := ⟨q0⟩
  constructor
  · rintro ⟨q0', t0, C₁, Q, hq0'e, hq0'q, ht0, hC₁sub, -, -, -, -, -, hcard, hpos, hneg⟩
    obtain rfl := hq0u _ hq0'e hq0'q
    obtain rfl := (repTupB_nil_iff (hnotup q0')).1 ht0
    have hC₁ : C₁ = ∅ := by
      ext f; simp only [Finset.notMem_empty, iff_false]
      intro hf; have := hC₁sub hf; rw [hq0f] at this; exact this
    subst hC₁
    obtain ⟨g, hg⟩ := hpos P [] hP ((repTupB_nil_iff (hnotup P)).2 rfl)
    refine ⟨Q.image (gmap g), ?_, ?_, ?_⟩
    · intro f' hf'
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hf'
      exact hg.1 f hf
    · refine le_trans Finset.card_image_le ?_
      rw [Finset.image_empty, show (∅ : Finset (GAtom (B ⊕ ℕ))) = ⊥ from rfl,
        bot_symmDiff] at hcard
      exact hcard
    · intro e he hS
      refine hneg e [] he ((repTupB_nil_iff (hnotup e)).2 rfl) ?_
      refine ghomTo_trans ⟨g, fun f hf => ?_, by simp⟩ hS
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hf)
  · rintro ⟨S, hSP, hcard, hneg⟩
    obtain ⟨C, hC⟩ := exists_core S []
    have hCS : C ⊆ S := Finset.coe_subset.1 hC.1
    have hinl : Set.InjOn (Sum.inl : B → B ⊕ ℕ) (gvals (↑C : Set (GAtom B)) []) :=
      Sum.inl_injective.injOn
    have hQcoe : (↑(C.image (gmap (Sum.inl : B → B ⊕ ℕ))) : Set (GAtom (B ⊕ ℕ))) =
        gmap Sum.inl '' (↑C : Set (GAtom B)) := Finset.coe_image
    refine ⟨q0, [], ∅, C.image (gmap Sum.inl), hq0.1, hq0.2,
      (repTupB_nil_iff (hnotup q0)).2 rfl, by simp, ?_, ?_, ?_, by simp, ?_, ?_, ?_, ?_⟩
    · refine ⟨id, fun f hf => ?_, by simp⟩
      rw [hq0f] at hf; exact hf.elim
    · intro h _ v hv; obtain ⟨f, hf, -⟩ := hv; simp at hf
    · rw [hQcoe, gisCore_rename hinl]
      exact hC.2.1
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
      exact ⟨P, g, hP.1, hSP (Finset.mem_coe.2 (hCS hg)), rfl, by simp⟩
    · rw [Finset.image_empty, show (∅ : Finset (GAtom (B ⊕ ℕ))) = ⊥ from rfl, bot_symmDiff]
      refine le_trans Finset.card_image_le (le_trans (Finset.card_le_card hCS) hcard)
    · intro e t he ht
      obtain rfl := hPu e he
      obtain rfl := (repTupB_nil_iff (hnotup e)).1 ht
      rw [hQcoe, ghomTo_rename_left hinl]
      exact ghomTo_of_subset _ (fun f hf => hSP (Finset.mem_coe.2 (hCS hf)))
    · intro e t he ht hh
      obtain rfl := (repTupB_nil_iff (hnotup e)).1 ht
      rw [hQcoe, ghomTo_rename_left hinl] at hh
      exact hneg e he (ghomTo_trans hC.2.2.1 hh)

end EDF
