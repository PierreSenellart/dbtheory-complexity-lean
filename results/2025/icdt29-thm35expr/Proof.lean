import Spec
import Proof.Membership
import Proof.Hardness

/-!
# Theorem 3.5 (expression complexity): linear FC-Datalog with a fixed word is PSPACE-complete

* Membership (`fc_mem_PSPACE`, for every fixed word): an SO(TC) walk performs the top-down,
  depth-first evaluation of the program (`Proof.Walk`, `Proof.Complete`), in the spirit of
  the nondeterministic polynomial-space algorithm of Lemma 3.13.
* Hardness (`fc_PSPACE_hard`, for the word `0`): QSAT reduces, by a first-order
  interpretation, to programs over the single-letter word, whose two factors `ε` and `0` serve
  as Boolean values, as in Lemma 3.16.
-/

theorem main : MainStatement :=
  ⟨fc_mem_PSPACE, ⟨FCProof.q1, fc_PSPACE_hard⟩⟩
