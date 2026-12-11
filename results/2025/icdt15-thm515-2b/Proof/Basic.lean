import Problem

/-!
# Repairs exist iff a fitting candidate exists

Edit distances are natural numbers, so among the fitting candidates one with the least
edit distance to the input query is a repair.
-/

namespace Problem

theorem isRepair_exists_iff (x : Instance) :
    (∃ q', x.IsRepair q') ↔ ∃ q', x.Candidate q' ∧ q'.Fits x.pos x.neg := by
  constructor
  · rintro ⟨q', h1, h2, _⟩
    exact ⟨q', h1, h2⟩
  · intro h
    classical
    have hex : ∃ n, ∃ q', x.Candidate q' ∧ q'.Fits x.pos x.neg ∧ editDist x.query q' = n :=
      let ⟨q', h1, h2⟩ := h
      ⟨_, q', h1, h2, rfl⟩
    obtain ⟨q', h1, h2, h3⟩ := Nat.find_spec hex
    refine ⟨q', h1, h2, ?_⟩
    rintro ⟨q'', c1, c2, c3, c4⟩
    apply c4
    have := Nat.find_min' hex ⟨q'', c1, c2, rfl⟩
    unfold EditDistLE
    omega

theorem isYes_iff (b : Param) (x : Instance) :
    IsYes b x ↔ x.WellFormed ∧ x.numExamples ≤ (b : ℕ) ∧
      ∃ q', x.Candidate q' ∧ q'.Fits x.pos x.neg := by
  unfold IsYes
  rw [isRepair_exists_iff]

end Problem
