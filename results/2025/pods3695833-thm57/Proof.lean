import Spec
import Proof.Final

/-!
# Theorem 5.7: `DiversityExplicit[δ]` is NP-hard for a monotone, efficiently computable
diversity function extending an ultrametric

The witness `Proof.Red.qq` is the ultrametric `u(a, b) = 2 ^ size (a xor b) - 1` with the
diversity function `Proof.δ`; NP-hardness comes from the first-order reduction
`Proof.Red.red` from Exact Cover.
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  ⟨Proof.Red.qq, NP.hard_of_relOrderedReduction Proof.Red.red exactCover_NP_hard⟩
