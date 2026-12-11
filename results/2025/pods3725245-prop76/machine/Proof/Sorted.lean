import Spec

/-! # Lists of facts already in the canonical order of `Spec.sortedFacts` -/

open Problem Spec

namespace Proof

theorem sortedFacts_toFinset {l : List Fact}
    (h : l.Pairwise (fun a b => factKey a < factKey b)) : sortedFacts l.toFinset = l := by
  have hk : l.toFinset.image factKey = (l.map factKey).toFinset := by
    ext; simp
  have hp : (l.map factKey).Pairwise (· < ·) := List.pairwise_map.2 h
  have hsort : (l.map factKey).toFinset.sort (· ≤ ·) = l.map factKey :=
    (List.toFinset_sort _ hp.nodup).2 (hp.imp le_of_lt)
  rw [sortedFacts, hk, hsort, List.map_map]
  conv_rhs => rw [← List.map_id l]
  rfl

theorem key_lt_of_tail_lt {a b : Fact} (h : @LT.lt ℕ _ a.1 b.1) : factKey a < factKey b :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

theorem key_lt_of_head_lt {a b : Fact} (h1 : @Eq ℕ a.1 b.1) (h2 : a.2.1 = b.2.1)
    (h3 : @LT.lt ℕ _ a.2.2 b.2.2) : factKey a < factKey b :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨h1, Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨h2, h3⟩)⟩)

end Proof
