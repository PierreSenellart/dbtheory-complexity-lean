import Spec
import Proof.Mem.Main
import Proof.Hard.PolyTime

/-!
# Theorem 4, first claim: answering datalog^○◇ queries is `PSPACE`-complete (data complexity)

* Membership (`Proof.Mem.membership`): for a fixed query, a database admits a countermodel to the
  candidate answer exactly when a lasso exists in a graph whose nodes are windows of `2K + 1`
  slices of a model together with summaries of its past and its future (`Proof.Mem.lasso_iff`);
  the lasso is searched in polynomial space with Savitch's reachability algorithm.
* Hardness (`Proof.Hard.reduce_correct`, `Proof.Hard.pt_reduce`): true prenex CNF quantified
  Boolean formulas reduce in polynomial time to the answering problem for one fixed program, which
  runs a binary counter along the timeline and accumulates the values of the quantifier prefix.
-/

open Cslib.Complexity

theorem main : MainStatement :=
  ⟨Proof.Mem.membership, ⟨Proof.Hard.param,
    TQBFCNF_pspaceHard.trans ⟨Proof.Hard.reduce, Proof.Hard.pt_reduce, Proof.Hard.reduce_correct⟩⟩⟩
