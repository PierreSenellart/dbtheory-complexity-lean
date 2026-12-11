import Proof.Checks

/-!
# The combinatorial core: every word is caught by a view iff no target is reachable
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Thm1

open FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Language.transSys.Structure A] [LinearOrder A]

/-- Some view automaton accepts `w`: the format automaton (on `m0`), a clause automaton on
a clause of its group, or a link automaton. -/
def AnyView (m0 : A) (w : List (LTag × A)) : Prop :=
  AccL .F m0 w ∨ (∃ g c, RelMap (grp g) ![c] ∧ AccL (.C g) c w) ∨ (∃ g z, AccL (.L g) z w)

theorem core {xs : List A} (hE : Enum xs) [Nonempty A] (m0 s0 e0 : A) :
    (∀ u : List (LTag × A), (∀ a ∈ u, IsSymT a.1) →
      AnyView m0 ((.start, s0) :: (u ++ [(.stop, e0)]))) ↔ ¬ SuccinctReachable A := by
  rw [reach_iff]
  constructor
  · rintro hall ⟨bl, hK, hS, hC⟩
    rcases hall (W xs bl) (syms_W xs bl) with hF | ⟨g, c, hc, hCacc⟩ | ⟨g, z, hL⟩
    · exact (accF_iff hE m0 s0 e0 _ (syms_W xs bl)).1 hF ⟨bl, hK, rfl⟩
    · obtain ⟨p, hp, rfl, hns⟩ := (accC_iff hE g c s0 e0 bl).1 hCacc
      exact hns ((sat_iff _ _).1 (hS p hp) c hc)
    · exact (not_LV_none_iff bl).2 hC g z ((accL_iff hE g z s0 e0 bl).1 hL)
  · intro hno u hu
    by_cases hF : AccL .F m0 ((.start, s0) :: (u ++ [(.stop, e0)]))
    · exact Or.inl hF
    · have := (not_congr (accF_iff hE m0 s0 e0 u hu)).1 hF
      push Not at this
      obtain ⟨bl, hK, rfl⟩ := this
      by_cases hS : ∀ p ∈ bl, Sat p.1 p.2
      · have hC : ¬ bl.IsChain LinkOK := fun hC => hno ⟨bl, hK, hS, hC⟩
        rw [← not_LV_none_iff] at hC
        push Not at hC
        obtain ⟨g, z, hz⟩ := hC
        exact Or.inr (Or.inr ⟨g, z, (accL_iff hE g z s0 e0 bl).2 hz⟩)
      · push Not at hS
        obtain ⟨p, hp, hns⟩ := hS
        rw [sat_iff] at hns
        push Not at hns
        obtain ⟨c, hc, hnc⟩ := hns
        exact Or.inr (Or.inl ⟨p.1, c, hc, (accC_iff hE p.1 c s0 e0 bl).2 ⟨p, hp, rfl, hnc⟩⟩)

end Thm1
