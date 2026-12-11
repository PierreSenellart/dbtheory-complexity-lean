import Spec
import Proof.Membership
import Proof.Hardness

/-!
# Theorem 5.15(2), second sentence: the proof

* Membership (`Spec.mem_coNP`): a repair exists iff a candidate fits the examples
  (`Problem.isYes_iff`); for at most `b` examples, no candidate fits iff the labelled product
  of the positive examples is unsafe or maps to a negative example (`Problem.fit_sound`,
  `Problem.fit_complete`). The complement of the problem is then defined by an existential
  second-order sentence over the word structures, guessing the equality of the binary numbers,
  the alignment of list entries, and the homomorphism.
* Hardness (`Hard.hard`): non-3-colorability reduces to the bound `2`, a graph being mapped to
  the Boolean instance with the graph as positive example and the triangle as negative example.
-/

theorem main : MainStatement :=
  ⟨Spec.mem_coNP, ⟨Problem.bTwo, Hard.hard⟩⟩
