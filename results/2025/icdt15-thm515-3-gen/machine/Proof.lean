import Spec
import Proof.Upper
import Proof.Hardness

/-!
# Theorem 5.15(3) for `⪯^edit-dist`-generalization-verification

* Upper bound (`upper`, in `Proof/Upper.lean`): the problem is in `Σ^p_3`. We show that the
  complement is described by the `∃∀∃` pattern of the paper's proof: a yes-instance is a fitting
  candidate together with cores `C₁` of `q`, `C₂` of `q'` and a renaming `ρ`, such that no
  generalization candidate `D` (presented by one of its cores, renamed so that its answer
  variables are those of `q`) is closer to some core `C₁'` of `q`.
* Lower bound (`hardness`, in `Proof/Hardness.lean`): `Π^p_2`-hardness, following the paper's
  reduction for generalizations: the query is `q_max` (one variable, every relation reflexively),
  so every CQ is a generalization candidate and `edit-dist(q_max, q'') = ℓ + |core(q'')|`. The
  `Σ^p_2`-hardness of the bounded fitting problem (cited from [GLS99] in the paper) is replaced by
  a direct gadget reduction from `∃∀`-quantified formulas (`Proof/Gadget.lean`).
-/

theorem main : MainStatement := ⟨upper, hardness⟩
