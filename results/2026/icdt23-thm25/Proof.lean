import Spec
import Proof.FOMain

/-!
# Theorem 25: uniform one-boundedness of full-deds is EXPTIME-hard

The proof follows the paper's reduction (from the entailment of a fact by a single full-tgd,
turned into the full-ded `d₁ ∧ … ∧ d_|D| ∧ body → head ∨ goal`), instantiated on the
library's EXPTIME-hard problem `ATMAcceptSpace`: the single rule simulates the game of an
alternating machine on its configurations (see `Proof/PLAN.md` and `Proof/Data.lean`), and a
gadget makes the chase of the facts always need two steps, playing the role of the paper's
Proposition 31. The semantic part is `Proof.isYes_inst_iff`, the first-order reduction is
`Proof.red`.
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  EXPTIME.hard_of_relOrderedReduction Proof.red atmAcceptSpace_EXPTIME_hard
