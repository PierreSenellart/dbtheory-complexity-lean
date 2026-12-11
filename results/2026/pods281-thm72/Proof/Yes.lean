import Proof.ACQ

/-! # The instance is a yes-instance exactly when the digraph has a Hamilton circuit -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Proof

open Spec Problem DescriptiveComplexity

variable {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] (R : A → A → Prop)

theorem databaseOver_dbI : DatabaseOver schema (dbI R) := by
  intro f hf
  rcases (mem_dbI R f).mp hf with ⟨u, v, -, rfl⟩ | rfl | ⟨v, rfl⟩ <;>
    simp [schema]

theorem cqOver_queryI : CQOver schema (queryI A) := by
  refine ⟨fun a ha => ?_, fun x hx => ?_⟩
  · rcases (mem_bodyI a).mp ha with rfl | ⟨v, rfl⟩ | rfl | ⟨v, rfl⟩ <;> simp [schema]
  · simp only [queryI, List.mem_map] at hx
    obtain ⟨v, -, rfl⟩ := hx
    exact mem_vars.mpr ⟨_, (mem_bodyI _).mpr (Or.inr (Or.inr (Or.inr ⟨v, rfl⟩))), by simp⟩

theorem threshold_iff (c : Case) (g : A → A) (hg : Good R g) :
    ((thrI A c : ℚ) : ℝ) ≤ delta (param c).vol (queryI A) (dbI R) {(As A).map (val ∘ g)} ↔
      Function.Bijective g := by
  cases c
  · rw [show (param .elem).vol = .elem from rfl, delta_elem, ← card_le_image_iff]
    simp only [thrI, Rat.cast_natCast]
    exact Nat.cast_le
  · rw [show (param .elemW).vol = .elemW fun k => (k : NNReal) from rfl, delta_elemW,
      ← sum_le_iff]
    simp [thrI]
  · rw [show (param .qd).vol = .qd from rfl, ← card_factOf_iff]
    simp only [delta, Finset.mem_singleton, Set.iUnion_iUnion_eq_left, betaQD_eq R hg,
      Set.ncard_coe_finset, toFinset_atoms hg.1, thrI]
    push_cast
    exact_mod_cast Iff.rfl

theorem isYes_Iex (c : Case) : IsYes (param c) (Iex R c) ↔ TourOn R := by
  rw [← good_iff_tour]
  have hs : ∀ c : Case, (param c).schema = schema := fun c => by cases c <;> rfl
  unfold IsYes
  simp only [Iex, hs, List.not_mem_nil, false_imp_iff, imp_true_iff, true_and,
    List.toFinset_nil, Finset.empty_union]
  rw [and_iff_right (databaseOver_dbI R), and_iff_right cqOver_queryI,
    and_iff_right isACQ_queryI, exists_answer_iff]
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, (threshold_iff R c g hg).mp h⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, (threshold_iff R c g hg).mpr h⟩

end Proof
