import Spec
import Proof.Main

/-!
# Theorem 6.3 (decision variant): `DiversityImplicit[δ_sum-min]` is NP-hard

The fixed part `Proof.theParam` is the implicit schema of the paper's proof (CNF formulas,
`⟦φ⟧ = {(α, 0)} ∪ {(α, 1) | α ⊨ φ}`), with the ultrametric `(1/4)^i`, `i` the length of the
longest common prefix of the paths; Root, Children, Member and the distance are given by
Turing machines (`Proof.Param`). SAT reduces to the problem by the ordered first-order
reduction `Proof.sat_ordered_fo_reduction_diversity`, which asks for `2 ^ N + 1` elements
(see `Proof/Interp.lean` for why `k` cannot be the paper's `n + 2`).
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  ⟨Proof.theParam,
    NP.hard_of_orderedReduction Proof.sat_ordered_fo_reduction_diversity sat_NP_hard⟩
