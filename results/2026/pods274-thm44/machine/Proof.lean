import Spec
import Proof.Hardness
import Proof.Membership

/-!
# Proof of Theorem 4.4

For every non-hierarchical self-join-free Boolean conjunctive query `Q`, Bag-Set Maximization
Decision for `Q` is NP-complete:

* membership in NP (`Proof.mem_NP`, Proposition 4.3): guess the values of the facts of `D` and
  `Dr` (to check that they are databases for `Q`) and at least `τ` distinct satisfying
  assignments, whose facts lie in `D ∪ Dr` and add at most `θ` facts to `D`;
* NP-hardness (`Proof.npHard`): a reduction from Clique following the construction of the
  paper's proof (`R`, `S`, `T` atoms, all variables other than `A`, `B` fixed to one value), with
  edge codes as `B`-values; see `Proof.Reduction`.
-/

theorem main : MainStatement := fun q => ⟨Proof.mem_NP q, Proof.npHard q⟩
