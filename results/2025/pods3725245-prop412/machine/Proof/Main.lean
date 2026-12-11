import Proof.Correct
import Proof.PolyTime

/-!
# The reduction from vertex cover is correct
-/

namespace Proof

open Problem Cslib.Complexity

/-- **Correctness of the reduction** (Proposition 4.11 of the full version, for the gadget of
Proposition 4.13). -/
theorem reduce_correct (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ reduce x ∈ {i | IsYes i} := by
  obtain ⟨G, k⟩ := x
  rw [mem_VertexCover_iff_exists_card_le_mk]
  simp only [Set.mem_ofPred_eq, reduce, outFacts, outK]
  split_ifs with hk
  · constructor
    · rintro ⟨-, S, -, hS, hcard⟩
      exact forward hS hcard
    · intro h
      obtain ⟨S, hSV, hS, hcard⟩ := backward h
      exact ⟨hk, S, hSV, hS, hcard⟩
  · constructor
    · rintro ⟨hk', -⟩
      exact absurd hk' hk
    · rintro ⟨D', ⟨-, hnot⟩, hcard⟩
      simp only [Nat.le_zero, Finset.card_eq_zero] at hcard
      subst hcard
      exact (hnot ⟨badFacts, ⟨by simp [badFacts], by simp [badFacts, Fact.head, Fact.tail]⟩,
        by simp [walkLabel, L, badFacts, Fact.label]⟩).elim

end Proof
