import Spec

/-!
# The optimistic classifier with exactly `p + 1` negative examples

With `k = 2p + 1` and exactly `p + 1` negative vector elements (disjoint from the
positive ones), the optimistic `k`-NN classifier is positive at a point iff some
negative example has at least `p + 1` positive examples at most as far as itself.
-/

namespace Proof

open Spec

variable {U : Type}

/-- The classifier, for an arbitrary distance function `d`. -/
def ClassifD (r : Rels U) (k : ℕ) (d : U → ℕ) : Prop :=
  ∃ T : U → Prop, (∀ a, T a → r.IsVec a) ∧ {a | T a}.ncard = k ∧
    k < 2 * {a | T a ∧ r.plus a}.ncard ∧
    ∀ t, T t → ∀ u, r.IsVec u → ¬T u → d t ≤ d u

theorem classif_eq (r : Rels U) (k : ℕ) (z : U → Prop) :
    r.Classif k z = ClassifD r k (r.dist z) := rfl

section Down

variable [DecidableEq U] (V : Finset U) (d : U → ℕ)

/-- `D` is a down-set of `V` for `d`: everything in `D` is at most as far as
everything of `V` outside `D`. -/
def IsDown (D : Finset U) : Prop := ∀ a ∈ D, ∀ b ∈ V, b ∉ D → d a ≤ d b

theorem exists_down (n : ℕ) : ∀ D E : Finset U, D ⊆ E → E ⊆ V → IsDown V d D →
    IsDown V d E → D.card + n ≤ E.card →
    ∃ T, D ⊆ T ∧ T ⊆ E ∧ IsDown V d T ∧ T.card = D.card + n := by
  induction n with
  | zero => intro D E hDE _ hD _ _; exact ⟨D, subset_rfl, hDE, hD, rfl⟩
  | succ n ih =>
    intro D E hDE hEV hD hE hcard
    have hne : (E \ D).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [Finset.sdiff_eq_empty_iff_subset] at h
      have := Finset.card_le_card h
      omega
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (E \ D) d hne
    rw [Finset.mem_sdiff] at ha
    have hD' : IsDown V d (insert a D) := by
      intro x hx b hb hbn
      rw [Finset.mem_insert, not_or] at hbn
      rcases Finset.mem_insert.mp hx with rfl | hx
      · by_cases hbE : b ∈ E
        · exact hmin b (Finset.mem_sdiff.mpr ⟨hbE, hbn.2⟩)
        · exact hE x ha.1 b hb hbE
      · exact hD x hx b hb hbn.2
    have hc : (insert a D).card = D.card + 1 := Finset.card_insert_of_notMem ha.2
    obtain ⟨T, h1, h2, h3, h4⟩ := ih (insert a D) E
      (Finset.insert_subset ha.1 hDE) hEV hD' hE (by omega)
    exact ⟨T, (Finset.subset_insert a D).trans h1, h2, h3, by omega⟩

end Down

theorem ncard_eq_filter_card [Fintype U] (P : U → Prop) [DecidablePred P] :
    {a | P a}.ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext a
  simp

/-- The classifier with exactly `p + 1` negative examples. -/
theorem classifD_iff [Finite U] (r : Rels U) (p : ℕ)
    (hdisj : ∀ a, r.plus a → ¬r.minus a) (hneg : {a | r.minus a}.ncard = p + 1)
    (d : U → ℕ) :
    ClassifD r (2 * p + 1) d ↔ ∃ t, r.minus t ∧ p + 1 ≤ {s | r.plus s ∧ d s ≤ d t}.ncard := by
  classical
  have := Fintype.ofFinite U
  rw [ncard_eq_filter_card] at hneg
  constructor
  · rintro ⟨T, hTV, hTc, hmaj, hdist⟩
    rw [ncard_eq_filter_card] at hTc hmaj
    set Tf := Finset.univ.filter T
    have hsplit : (Finset.univ.filter fun a => T a ∧ r.plus a).card +
        (Finset.univ.filter fun a => T a ∧ r.minus a).card ≤ Tf.card := by
      rw [← Finset.card_union_of_disjoint]
      · apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [Tf, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ha with h | h <;> exact h.1
      · rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact hdisj a ha.2 hb.2
    have hlt : (Finset.univ.filter fun a => T a ∧ r.minus a).card <
        (Finset.univ.filter r.minus).card := by omega
    obtain ⟨t, ht, htn⟩ : ∃ t, r.minus t ∧ ¬T t := by
      by_contra hcon
      push Not at hcon
      have : Finset.univ.filter r.minus ⊆ Finset.univ.filter fun a => T a ∧ r.minus a := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ⟨hcon a ha, ha⟩
      have := Finset.card_le_card this
      omega
    refine ⟨t, ht, ?_⟩
    rw [ncard_eq_filter_card]
    have : (Finset.univ.filter fun a => T a ∧ r.plus a) ⊆
        Finset.univ.filter fun s => r.plus s ∧ d s ≤ d t := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨ha.2, hdist a ha.1 t (Or.inr ht) htn⟩
    have := Finset.card_le_card this
    omega
  · rintro ⟨t, ht, hP⟩
    rw [ncard_eq_filter_card] at hP
    set V := Finset.univ.filter r.IsVec
    set Pset := Finset.univ.filter fun s => r.plus s ∧ d s ≤ d t
    set Lt := V.filter fun u => d u < d t
    set M := Lt ∪ Pset
    have hMV : M ⊆ V := by
      intro a ha
      simp only [M, Lt, Pset, V, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at ha ⊢
      rcases ha with h | h
      · exact h.1
      · exact Or.inl h.1
    have hMle : ∀ a ∈ M, d a ≤ d t := by
      intro a ha
      simp only [M, Lt, Pset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at ha
      rcases ha with h | h
      · exact h.2.le
      · exact h.2
    have hMdown : IsDown V d M := by
      intro a ha b hb hbM
      refine (hMle a ha).trans ?_
      by_contra hlt
      push Not at hlt
      exact hbM (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hlt⟩))
    have hemp : IsDown V d ∅ := by intro a ha; simp at ha
    have hVdown : IsDown V d V := by intro a _ b hb hbV; exact absurd hb hbV
    -- the plus count of a finset of vectors
    have hcount : ∀ T : Finset U, T ⊆ V →
        T.card ≤ (T.filter r.plus).card + (T.filter r.minus).card := by
      intro T hT
      calc T.card ≤ (T.filter r.plus ∪ T.filter r.minus).card := by
            apply Finset.card_le_card
            intro a ha
            have := hT ha
            simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, Rels.IsVec] at this
            rcases this with h | h
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h⟩)
        _ ≤ _ := Finset.card_union_le _ _
    have hconv : ∀ T : Finset U, IsDown V d T → T ⊆ V → T.card = 2 * p + 1 →
        p + 1 ≤ (T.filter r.plus).card → ClassifD r (2 * p + 1) d := by
      intro T hTd hTV hTc hTp
      refine ⟨fun a => a ∈ T, fun a ha => ?_, ?_, ?_, ?_⟩
      · have := hTV ha
        simpa [V] using this
      · rw [ncard_eq_filter_card]
        simpa using hTc
      · rw [ncard_eq_filter_card]
        have : (Finset.univ.filter fun a => a ∈ T ∧ r.plus a) = T.filter r.plus := by
          ext a; simp
        rw [this]
        omega
      · intro a ha u hu hun
        exact hTd a ha u (by simpa [V] using hu) hun
    by_cases hM : 2 * p + 1 ≤ M.card
    · obtain ⟨T, -, hTM, hTd, hTc⟩ :=
        exists_down V d (2 * p + 1) ∅ M (Finset.empty_subset _) hMV hemp hMdown (by simpa)
      simp only [Finset.card_empty, zero_add] at hTc
      apply hconv T hTd (hTM.trans hMV) hTc
      have hTV := hTM.trans hMV
      have h1 := hcount T hTV
      -- the negatives of `T` avoid `t`
      have hneg' : T.filter r.minus ⊆ (Finset.univ.filter r.minus).erase t := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rw [Finset.mem_erase, Finset.mem_filter]
        refine ⟨?_, Finset.mem_univ _, ha.2⟩
        rintro rfl
        have := hMle a (hTM ha.1)
        have hm := hTM ha.1
        simp only [M, Lt, Pset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hm
        rcases hm with h | h
        · exact lt_irrefl _ h.2
        · exact hdisj a h.1 ha.2
      have h2 := Finset.card_le_card hneg'
      rw [Finset.card_erase_of_mem (by simpa using ht)] at h2
      omega
    · push Not at hM
      have hPV : Pset ⊆ V := fun a ha => hMV (Finset.mem_union_right _ ha)
      have hVc : 2 * p + 2 ≤ V.card := by
        have hd : Disjoint Pset (Finset.univ.filter r.minus) := by
          rw [Finset.disjoint_left]
          intro a ha hb
          simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact hdisj a ha.1 hb
        have := Finset.card_union_of_disjoint hd
        have hsub : Pset ∪ Finset.univ.filter r.minus ⊆ V := by
          intro a ha
          rcases Finset.mem_union.mp ha with h | h
          · exact hPV h
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
            simp [V, Rels.IsVec, h]
        have := Finset.card_le_card hsub
        omega
      obtain ⟨T, hMT, hTV, hTd, hTc⟩ := exists_down V d (2 * p + 1 - M.card) M V hMV
        subset_rfl hMdown hVdown (by omega)
      apply hconv T hTd hTV (by omega)
      have : Pset ⊆ T.filter r.plus := by
        intro a ha
        rw [Finset.mem_filter]
        refine ⟨hMT (Finset.mem_union_right _ ha), ?_⟩
        simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ha.1
      have := Finset.card_le_card this
      omega

end Proof
