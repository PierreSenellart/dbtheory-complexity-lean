import Spec
import Proof.Membership
import Proof.Hardness

/-!
# Theorem 3.5 (expression complexity): linear FC-Datalog is `PSPACE`-complete

* Membership (`Proof.pspace_mem`): for every fixed word, deciding whether a program is a linear
  Boolean FC-Datalog program accepting the word is in `PSPACE`. This follows Lemma 3.13 of the paper:
  the top-down search of Lemma 3.8, with polynomially many pointers, decided deterministically by
  Savitch's reachability algorithm.
* Hardness (`Proof.Hard.pspaceHard`): for the word `a`, the problem is `PSPACE`-hard. The paper
  (Lemma 3.16) reduces from space-bounded Turing machine acceptance by encoding configurations
  over the factors `ε` and `a`; here the reduction starts instead from true quantified Boolean
  formulas in alternating prenex conjunctive normal form (`Cslib.Complexity.TQBFCNF`), which the
  library proves `PSPACE`-hard, and encodes the quantifier prefix with the same two factors.
-/

theorem main : MainStatement :=
  ⟨Proof.pspace_mem, ⟨Proof.Hard.q0, Proof.Hard.pspaceHard⟩⟩
