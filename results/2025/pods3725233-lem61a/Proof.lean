import Spec
import Proof.Membership
import Proof.Hardness
import DescriptiveComplexity.Problems.Sat.Hardness

/-!
# Lemma 6.1 (first sentence): deciding `δ̂ ∉ Δ(DC)` is NP-complete

* Membership (`Proof.wellFormed_problem_sigma`, in `Proof/Membership.lean`): an existential
  second-order definition guessing the proper subset `V` of `[n]`, and the running sums and
  carries of the ripple-carry addition of the numerators of the constraints cut by `V`, whose
  total is then compared with the denominator. This is the paper's “a violated constraint can
  be compactly represented by `V`”.
* Hardness (`Proof.satReduction`, in `Proof/Hardness.lean`): an ordered first-order reduction
  from SAT, in the spirit of the paper's reduction from Hitting Set (see the module docstring
  there for why SAT replaces Hitting Set).
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  ⟨Proof.wellFormed_problem_sigma,
    NP.hard_of_orderedReduction Proof.satReduction sat_NP_hard⟩
