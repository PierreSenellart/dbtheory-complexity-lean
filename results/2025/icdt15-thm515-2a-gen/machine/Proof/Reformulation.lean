import Problem

/-!
The edit-distance minimality condition is irrelevant for existence: since `editDist`
takes values in `ℕ`, a candidate that fits `E` and contains `q` with minimal edit distance
always exists as soon as some such candidate exists.
-/

namespace Problem

theorem isYes_iff (x : Instance) :
    IsYes x ↔ x.WellFormed ∧ ∃ q', x.Candidate q' ∧ x.FitsAbove q' := by
  constructor
  · rintro ⟨hw, q', hc, hf, -⟩
    exact ⟨hw, q', hc, hf⟩
  · rintro ⟨hw, hex⟩
    classical
    have hn : ∃ n, ∃ q', x.Candidate q' ∧ x.FitsAbove q' ∧ editDist x.query q' = n :=
      let ⟨q', hc, hf⟩ := hex; ⟨_, q', hc, hf, rfl⟩
    obtain ⟨q', hc, hf, he⟩ := Nat.find_spec hn
    refine ⟨hw, q', hc, hf, ?_⟩
    rintro ⟨q'', hc'', hf'', hlt⟩
    exact Nat.find_min hn (he ▸ hlt) ⟨q'', hc'', hf'', rfl⟩

end Problem
