import Proof.ConcreteSch

/-! # The instance is a yes-instance iff the machine accepts -/

namespace Proof

open DescriptiveComplexity

namespace Conc

variable {A : Type} [LinearOrder A] [Fintype A] [Nonempty A] {M : TMData A}

theorem isYes_iff (h : GoodM M) : Problem.IsYes (inst M) ↔ M.AcceptsSpace := by
  have hS := sch_good h
  have hwf : Problem.WellFormed (inst M) := hS.wellFormed
  have hErr : ∀ a b c d, (sch h).Err a b c d ↔ ¬ TMP.Succ3 M a b c d ∨ TMP.Stop M b :=
    fun _ _ _ _ => Iff.rfl
  have hInit := sch_init h
  have hW := sch_W h
  have hB : Problem.Bounded (inst M).rules (inst M).goal ↔ M.AcceptsSpace := by
    change Problem.Bounded (inst M).rules (sch h).nG ↔ _
    constructor
    · intro hb
      by_contra hn
      exact Sch.not_bounded_of hS ((ctx h).not_valid_bounded h.1 h.2.1 hW hInit hErr hn
        (Classical.arbitrary A)) hb
    · intro hacc
      obtain ⟨N, hN⟩ := (ctx h).valid_bounded h.1 h.2.1 hW hInit hErr hacc
      exact Sch.bounded_of hS N hN
  exact ⟨fun hy => hB.mp hy.2, fun ha => ⟨hwf, hB.mpr ha⟩⟩

end Conc

end Proof
