import Spec
import Proof.Hardness
import Proof.Membership

/-!
# Theorem 7.1: `k-Counterfactual Explanation({0, 1}, D_H)` is NP-complete

* membership: an existential second-order definition (`Proof.problem_sigmaSODefinable`),
  conjoined with the well-formedness sentence;
* hardness: an ordered first-order reduction from Vertex Cover whose images are well
  formed (`Proof.hard`), following the paper's reduction through `p`-BMCF.
-/

theorem main : MainStatement := fun q =>
  ⟨(Proof.problem_sigmaSODefinable q).inf_ofSentence (Spec.wfSentence q), Proof.hard q⟩
