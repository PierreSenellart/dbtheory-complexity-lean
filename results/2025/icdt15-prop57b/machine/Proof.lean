import Spec
import Proof.Verifier
import Proof.Reduction

/-!
# Proof of Proposition 5.7 (second claim) of *Query Repairs*

Under the promise that both queries are cores, testing `edit-dist(q₁, q₂) ≤ n` is NP-complete.

* Upper bound (`Proof.S_mem_NP`): when both queries are cores, each is its own core
  (`Proof.core_eq`), so a yes-instance is witnessed by a renaming `ρ`; the verifier guesses its
  graph on the variables of `q₂` and checks the cost (`Proof.check`).
* Lower bound (`Proof.clique_reduces`): the paper's reduction from subgraph isomorphism, with
  the pattern graph a clique `K_m`, applied to `Clique`.
-/

open Cslib.Complexity in
theorem main : MainStatement :=
  ⟨⟨Proof.S, Proof.S_mem_NP, fun _ hp => Proof.S_iff hp⟩,
    fun T hT => Clique_npHard.trans (Proof.clique_reduces T hT)⟩
