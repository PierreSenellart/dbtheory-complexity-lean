import Spec

/-!
# The word of a structure, read along a sorted list of its elements
-/

noncomputable section

namespace Proof

open FirstOrder Language Structure Spec Classical

variable {A : Type} [lang.Structure A] [Fintype A]

theorem rank_getElem (L : List A) (hnd : L.Nodup) (hall : ∀ x, x ∈ L)
    (hsort : L.Pairwise (Lt (A := A))) (hirr : ∀ x : A, ¬ Lt x x)
    (hasym : ∀ x y : A, Lt x y → ¬ Lt y x) (k : ℕ) (hk : k < L.length) :
    rank (Lt (A := A)) L[k] = k := by
  unfold rank
  have : (Finset.univ.filter fun y => Lt y L[k]) = (L.take k).toFinset := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hall y)
    constructor
    · intro h
      rcases lt_trichotomy j k with hjk | rfl | hjk
      · exact List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩
      · exact absurd h (hirr _)
      · exact absurd h (hasym _ _ (List.pairwise_iff_getElem.mp hsort k j hk hj hjk))
    · intro h
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
      simp only [List.length_take, List.getElem_take] at hi e
      have : i = j := (List.Nodup.getElem_inj_iff hnd).mp e
      subst this
      exact List.pairwise_iff_getElem.mp hsort i k hj hk (by omega)
  rw [this, List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _))]
  simp; omega

/-- **The word of a structure listed in increasing order.** -/
theorem word_eq_map (L : List A) (hnd : L.Nodup) (hall : ∀ x, x ∈ L)
    (hsort : L.Pairwise (Lt (A := A))) (hirr : ∀ x : A, ¬ Lt x x)
    (hasym : ∀ x y : A, Lt x y → ¬ Lt y x) (ltr : A → Letter)
    (hltr : ∀ (x : A) (c : Letter), Has c x ↔ ltr x = c) :
    word A = L.map ltr := by
  rw [word_eq A]
  have hcard : Fintype.card A = L.length := by
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
    congr 1
    ext x; simp [hall x]
  unfold wordOf
  apply List.ext_getElem
  · simp [hcard]
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    apply letterOf_eq
    intro c
    rw [List.length_map] at h2
    constructor
    · rintro ⟨x, hx, hc⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hall x)
      rw [rank_getElem L hnd hall hsort hirr hasym j hj] at hx
      subst hx
      exact ((hltr _ c).mp hc).symm
    · rintro rfl
      exact ⟨L[k], rank_getElem L hnd hall hsort hirr hasym k h2, (hltr _ _).mpr rfl⟩

end Proof

end
