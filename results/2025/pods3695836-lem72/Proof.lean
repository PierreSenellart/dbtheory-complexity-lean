import Spec
import Proof.Final
import DescriptiveComplexity.TransitiveClosureReach

/-!
# Proof of Lemma 7.2

Following Appendix J of the paper: a first-order reduction to `GLB-CQA(g())` from the
bipartite matching problem 2DM, which we obtain from directed reachability (REACH, NL-hard in
the library) by the standard construction (left side `{σ} ∪ V`, right side `V ∪ {τ}`; see
`Proof/Reach.lean`). The database instance is the one of Appendix J (`R(a, b, t)`, `S₁(b, a)`,
`S₂(b, a)` for each edge `(a, b)` of the bipartite graph, plus `R(⊥A, ⊥B, s)`, `S₁(⊥B, ⊥A)`,
`S₂(⊥B, ⊥A)`), and the target multiset is `{{s, n#t}}` with `n` the size of the left side
(`Proof/Glb.lean`). The interpretation is in `Proof/Interp.lean`, and its correctness in
`Proof/Correct.lean` and `Proof/Final.lean`.
-/

open DescriptiveComplexity Proof

theorem main : MainStatement := by
  intro q
  obtain ⟨s, t, hchain⟩ := q.descendingChain
  let K := max (max s.num.size s.den.size) (max t.num.size t.den.size)
  have hlt : ∀ n : ℕ, n.size ≤ K → n < 2 ^ K := fun n hn =>
    lt_of_lt_of_le (Nat.lt_size_self n) (Nat.pow_le_pow_right (by norm_num) hn)
  have hK1 : ∀ g : GT K, (valR s t g).num < 2 ^ K := by
    intro g
    unfold valR
    split_ifs
    · exact hlt _ (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact hlt _ (le_trans (le_max_left _ _) (le_max_right _ _))
  have hK2 : ∀ g : GT K, (valR s t g).den < 2 ^ K := by
    intro g
    unfold valR
    split_ifs
    · exact hlt _ (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact hlt _ (le_trans (le_max_right _ _) (le_max_right _ _))
  let red : REACH ≤ᶠᵒ[≤] (Spec.wellFormed q ⊓ Spec.problem q) :=
    { Tag := GT K
      dim := 2
      toInterpretation := interp K s t
      correct := fun A _ _ _ _ => correct q hchain hK1 hK2 A }
  exact @ComplexityClass.hard_of_orderedReduction NL FirstOrder.Language.stGraph (Spec.L q) _ _
    REACH _ red reach_NL_hard
