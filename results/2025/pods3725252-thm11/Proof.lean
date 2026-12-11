import Spec
import Proof.Hardness
import Proof.MemKernel

/-!
# Theorem 1.1: Another MCS is NP-complete, even for instances with `|Z| = O(n)`

* **Membership** (`AMProof.anotherMcs_mem_NP`, in `Proof/MemKernel.lean`): an
  existential second-order sentence guesses an MCS `X` (as positions of a string of
  `S`), the leftmost and rightmost embeddings of `X` and of the strings of `Z` into
  the strings of `S` (whose insertion windows certify maximality, `Proof/ListMCS.lean`),
  rank alignments of digits and of strings (certifying equality of symbols and of
  words, `Proof/Align.lean`), and an injection of `Z` into the positions of a longest
  string of `S` (certifying `|Z| ≤ n`).
* **Hardness** (`AMProof.anotherMcs_NP_hard`, in `Proof/Hardness.lean`): the
  reduction of Section 3 of the paper, from 3-SAT there and from SAT here, after a
  normalization of the formula (`Proof/Nice.lean`) providing the paper's
  without-loss-of-generality assumptions; its correctness is Lemmas 1–3 of the paper
  (`Proof/Concrete.lean`), and the first-order interpretation building the instance
  is in `Proof/Interp.lean`.
-/

theorem main : MainStatement := ⟨AMProof.anotherMcs_mem_NP, AMProof.anotherMcs_NP_hard⟩
