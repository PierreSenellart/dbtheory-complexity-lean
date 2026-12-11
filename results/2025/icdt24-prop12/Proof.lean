import Spec
import Proof.Hard
import Proof.MemFO

/-!
# Proposition 12: testing tree pattern transformations with interval variables is NP-complete

* Membership (`PF.mem`): an existential second-order sentence guesses the match of the body
  and of the head, the equality of subtrees, the alignment of siblings and of the images of
  interval variables, and the path to the node where the transformation applies
  (`Proof/MemFO.lean`); its correctness is `PF.sound` and `PF.complete`.
* Hardness (`PF.Hard.hard`): a first-order reduction from 3-colorability
  (`Proof/Hard*.lean`), in the spirit of the paper's reduction (reused node variables and
  interval variables absorbing the rest of a sequence of children).
-/

theorem main : MainStatement := ⟨PF.mem, PF.Hard.hard⟩
