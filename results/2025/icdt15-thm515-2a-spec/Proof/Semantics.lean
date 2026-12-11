import Problem

/-!
# The edit-distance condition is vacuous for existence

Since `editDist` takes values in `ℕ`, a CQ of `L` that fits `E` below `q` and has
least edit distance to `q` is a ⪯^edit-dist-specialization. Hence
⪯^edit-dist-specialization-existence is the existence of a CQ of `L` that fits `E`
and is contained in `q` (cf. the proof of Theorem 5.17 of the full version).
-/

namespace Problem

theorem isYes_iff (x : Instance) :
    IsYes x ↔ x.WellFormed ∧ ∃ q', x.InL q' ∧ x.FitsBelow q' := by
  constructor
  · rintro ⟨hw, q', hL, hF, -⟩
    exact ⟨hw, q', hL, hF⟩
  · rintro ⟨hw, hex⟩
    classical
    have hP : ∃ d, ∃ q', x.InL q' ∧ x.FitsBelow q' ∧ editDist x.query q' = d := by
      obtain ⟨q', hL, hF⟩ := hex
      exact ⟨_, q', hL, hF, rfl⟩
    obtain ⟨q', hL, hF, hd⟩ := Nat.find_spec hP
    refine ⟨hw, q', hL, hF, ?_⟩
    rintro ⟨q'', hL'', hF'', hlt, hnot⟩
    have hlt' : editDist x.query q'' < Nat.find hP := by
      unfold EditLe at hlt hnot; omega
    exact Nat.find_min hP hlt' ⟨q'', hL'', hF'', rfl⟩

end Problem
