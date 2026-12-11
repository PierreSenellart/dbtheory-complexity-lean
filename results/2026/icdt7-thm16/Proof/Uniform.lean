import Proof.Mode0

/-!
# The effect does not depend on a nonzero fresh part
-/

namespace Thm16

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

variable {q : Problem.Param} {A : Type} [Language.graph.Structure A] [LinearOrder A]
  [Finite A] [Nonempty A]

section

variable (u u' : B q A → Bool) (hx : xOf u = xOf u') (hY : Ynz u) (hY' : Ynz u')
include hx hY hY'

theorem hasOne_congr (a : B q A) (ha : Spec.IsRow q a) :
    Spec.HasOne q u a ↔ Spec.HasOne q u' a := by
  rw [isRow_iff] at ha
  rcases row_cases a ha with ⟨e, rfl⟩ | ⟨e, rfl⟩ | rfl | ⟨e, rfl⟩
  · rw [hasOne_c, hasOne_c]; simp [hY, hY']
  · exact iff_of_false (not_hasOne_o u e) (not_hasOne_o u' e)
  · rw [hasOne_t, hasOne_t]; simp [hY, hY']
  · exact iff_of_false (not_hasOne_o2 u e) (not_hasOne_o2 u' e)

theorem score_shape (a : B q A) (ha : Spec.IsRow q a) :
    ∃ base f : ℕ, Spec.sumScore q u a = base + f * F u ∧ Spec.sumScore q u' a = base + f * F u' ∧
      f ≤ 1 ∧ (f = 0 → base = 0) := by
  rw [isRow_iff] at ha
  rcases row_cases a ha with ⟨e, rfl⟩ | ⟨e, rfl⟩ | rfl | ⟨e, rfl⟩
  · refine ⟨vs u e, 1, ?_, ?_, le_rfl, by simp⟩
    · rw [sumScore_c]; ring
    · rw [sumScore_c]; unfold vs; rw [hx]; ring
  · exact ⟨0, 0, by rw [sumScore_o]; ring, by rw [sumScore_o]; ring, by simp, fun _ => rfl⟩
  · by_cases hT : tFull q = true
    · exact ⟨0, 1, by rw [sumScore_t, if_pos hT]; ring, by rw [sumScore_t, if_pos hT]; ring,
        le_rfl, by simp⟩
    · exact ⟨0, 0, by rw [sumScore_t, if_neg hT]; ring, by rw [sumScore_t, if_neg hT]; ring,
        by simp, fun _ => rfl⟩
  · exact ⟨0, 0, by rw [sumScore_o2]; ring, by rw [sumScore_o2]; ring, by simp, fun _ => rfl⟩

theorem full_of_nonzero (a : B q A) (ha : Spec.IsRow q a) (hnz : ¬Zero u a) : Full a := by
  rw [isRow_iff] at ha
  unfold Zero at hnz
  rcases row_cases a ha with ⟨e, rfl⟩ | ⟨e, rfl⟩ | rfl | ⟨e, rfl⟩
  · exact full_c e
  · exact absurd (not_not.mp hnz) (not_hasOne_o u e)
  · rw [not_not, hasOne_t] at hnz; exact full_t hnz.1
  · exact absurd (not_not.mp hnz) (not_hasOne_o2 u e)

theorem ahead_congr (p : Problem.Param) (a b : B q A) (ha : Spec.IsRow q a) (hb : Spec.IsRow q b) :
    Spec.AheadBy q p u a b ↔ Spec.AheadBy q p u' a b := by
  have h1 := hasOne_congr u u' hx hY hY' a ha
  have h2 := hasOne_congr u u' hx hY hY' b hb
  cases p
  · simp only [Spec.AheadBy, h1, h2]
  · simp only [Spec.AheadBy, h1, h2]
  · obtain ⟨b1, f1, e1, e1', k1, z1⟩ := score_shape u u' hx hY hY' a ha
    obtain ⟨b2, f2, e2, e2', k2, z2⟩ := score_shape u u' hx hY hY' b hb
    have p1 := F_pos u hY
    have p2 := F_pos u' hY'
    simp only [Spec.AheadBy, e1, e1', e2, e2']
    interval_cases f1 <;> interval_cases f2 <;> simp at z1 z2 ⊢ <;> omega
  · simp only [Spec.AheadBy]
    by_cases za : Zero u a
    · have za' : Zero u' a := fun h => za (h1.mpr h)
      rw [lexBefore_zero_iff u a b za, lexBefore_zero_iff u' a b za', h2]
    by_cases zb : Zero u b
    · have zb' : Zero u' b := fun h => zb (h2.mpr h)
      exact iff_of_false (not_lexBefore_zero u a b zb) (not_lexBefore_zero u' a b zb')
    have fa := full_of_nonzero u u' hx hY hY' a ha za
    have fb := full_of_nonzero u u' hx hY hY' b hb zb
    rw [lexBefore_full u a b fa fb, lexBefore_full u' a b fa fb]
    have hw : ∀ (c : B q A) (v : A), Spec.Wt q u c (vxCol v) ↔ Spec.Wt q u' c (vxCol v) := by
      intro c v
      unfold Spec.Wt
      have : u (vxCol v) = u' (vxCol v) := congrFun hx v
      rw [this]
    simp only [hw]

theorem rank_congr (a : B q A) (ha : Spec.IsRow q a) : Spec.rank q u a = Spec.rank q u' a := by
  unfold Spec.rank
  congr 1
  refine card_congr_pred fun b => ?_
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    unfold Spec.Precedes Spec.Ahead at h ⊢
    rwa [← ahead_congr u u' hx hY hY' q b a hb ha, ← ahead_congr u u' hx hY hY' q a b ha hb]
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    unfold Spec.Precedes Spec.Ahead at h ⊢
    rwa [ahead_congr u u' hx hY hY' q b a hb ha, ahead_congr u u' hx hY hY' q a b ha hb]

theorem effect_congr [Fintype (B q A)] : Spec.effect q u = Spec.effect q u' := by
  classical
  rw [effect_eq, effect_eq]
  refine Finset.sup_congr rfl fun a ha => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rw [← displ_eq u a ha, ← displ_eq u' a ha, rank_congr u u' hx hY hY' a ha]

end

end Thm16
