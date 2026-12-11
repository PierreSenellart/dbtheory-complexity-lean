import Problem

/-! The Shapley value of a fact whose marginal contribution is `1` exactly when no blocker
is present and a property `φ` fails on the remaining players. -/

namespace Proof

open Finset

theorem shapley_gadget {A : Finset Problem.Fact → ℚ} {Dn Dx : Finset Problem.Fact}
    {f : Problem.Fact} (G B : Finset Problem.Fact) (hf : f ∈ Dn)
    (hsplit : Dn.erase f = G ∪ B) (hGB : Disjoint G B)
    (φ : Finset Problem.Fact → Prop) [DecidablePred φ]
    (hmarg : ∀ C ⊆ Dn.erase f, A (insert f C ∪ Dx) - A (C ∪ Dx) =
      if Disjoint C G ∧ ¬ φ (C ∩ B) then 1 else 0) :
    Problem.shapley A Dn Dx f = ∑ C ∈ B.powerset,
      if ¬ φ C then ((C.card.factorial * (B.card + G.card - C.card).factorial : ℕ) : ℚ) /
        ((B.card + G.card + 1).factorial : ℚ) else 0 := by
  have hcard : Dn.card = B.card + G.card + 1 := by
    rw [← Finset.card_erase_add_one hf, hsplit, Finset.card_union_of_disjoint hGB]; ring
  unfold Problem.shapley
  simp only [sub_sub_sub_cancel_right]
  rw [hsplit]
  have hsub : B.powerset ⊆ (G ∪ B).powerset := by
    intro C hC
    simp only [Finset.mem_powerset] at hC ⊢
    exact hC.trans Finset.subset_union_right
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun C hC => ?_
    simp only [Finset.mem_powerset] at hC
    have hCG : Disjoint C G := Finset.disjoint_of_subset_left hC hGB.symm
    have hCB : C ∩ B = C := Finset.inter_eq_left.2 hC
    rw [hmarg C (hsplit ▸ hC.trans Finset.subset_union_right), hCB]
    have hle : C.card ≤ B.card := Finset.card_le_card hC
    have e : Dn.card - C.card - 1 = B.card + G.card - C.card := by omega
    by_cases hφ : φ C
    · simp [hφ]
    · have e2 : B.card + G.card + 1 - C.card - 1 = B.card + G.card - C.card := by omega
      simp [hφ, hCG, hcard, e2]
  · intro C hC hCB
    simp only [Finset.mem_powerset] at hC hCB
    have hm := hmarg C (hsplit ▸ hC)
    have hnd : ¬ Disjoint C G := by
      intro hd
      apply hCB
      intro x hx
      rcases Finset.mem_union.1 (hC hx) with h | h
      · exact absurd h (Finset.disjoint_left.1 hd hx)
      · exact h
    rw [hm]; simp [hnd]

end Proof
