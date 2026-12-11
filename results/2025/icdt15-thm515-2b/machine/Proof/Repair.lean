import Problem

/-!
# Repair existence is fitting existence

The proximity pre-order compares natural numbers (edit distances), so among the candidates fitting
`E` one with least edit distance to `q` is a repair (Theorem 5.9, Theorem 5.17 of the full version).
-/

open Problem

namespace Proof

theorem exists_repair_iff (x : Instance) :
    (∃ q', x.IsRepair q') ↔ ∃ q', x.Candidate q' ∧ q'.Fits x.pos x.neg := by
  constructor
  · rintro ⟨q', h1, h2, -⟩
    exact ⟨q', h1, h2⟩
  · intro h
    classical
    have hex : ∃ n, ∃ q', x.Candidate q' ∧ q'.Fits x.pos x.neg ∧ editDist x.query q' = n := by
      obtain ⟨q', h1, h2⟩ := h
      exact ⟨_, q', h1, h2, rfl⟩
    obtain ⟨q₀, h1, h2, h3⟩ := Nat.find_spec hex
    refine ⟨q₀, h1, h2, ?_⟩
    rintro ⟨q'', c'', f'', hlt, hnot⟩
    unfold EditDistLE at hlt hnot
    have hlt' : editDist x.query q'' < Nat.find hex := by omega
    exact Nat.find_min hex hlt' ⟨q'', c'', f'', rfl⟩

theorem isYes_iff (b : Param) (x : Instance) :
    IsYes b x ↔ x.WellFormed ∧ x.numExamples ≤ (b : ℕ) ∧
      ∃ q', x.Candidate q' ∧ q'.Fits x.pos x.neg := by
  unfold IsYes
  rw [exists_repair_iff]

end Proof
