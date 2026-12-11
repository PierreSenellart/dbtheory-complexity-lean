import Spec
import Proof.Rep

/-!
# Theorem 27: deciding `CQ¹¬_HT` membership is NP-hard

The paper derives the result from the NP-hardness of one-boundedness of linear full tgds
(Kanellakis) and the characterization of `CQ¹¬_HT` by one-boundedness (Corollary 24). Here
the same idea is carried out directly, by an ordered first-order reduction from
3-colorability (`Proof.Sem`, `Proof.Interp`, `Proof.WF`, `Proof.Rep`): the graph `G` is sent
to the query `q_G` whose tgd `R(x) ∧ C(x, y) → R(y)` is linear, and is one-bounded exactly
when `G` is 3-colorable; the one-bounded case gives the Homomorphism Theorem through the
database `F ∪ t(F)`, and the other case is refuted by the two-step unfolding of the tgd.
-/

open DescriptiveComplexity

instance : Nonempty Thm27.Tg := ⟨.p0⟩

/-- The reduction from 3-colorability to well-formed `CQ¹¬_HT` membership. -/
noncomputable def threeCol_ordered_fo_reduction_cqHT :
    ThreeCol ≤ᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) where
  Tag := Thm27.Tg
  dim := 2
  toInterpretation := Thm27.interp
  correct _ _ _ _ _ := Thm27.correct

theorem main : MainStatement :=
  NP.hard_of_orderedReduction threeCol_ordered_fo_reduction_cqHT threeCol_NP_hard
