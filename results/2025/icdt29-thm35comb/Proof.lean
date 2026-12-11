import Spec
import Proof.Complete7
import Proof.Hard11

/-!
# Theorem 3.5 (combined complexity): linear FC-Datalog model checking is PSPACE-complete

* Membership (`FCD.member`): an SO(TC) walk over the word structure of the instance runs the
  nondeterministic depth-first evaluation of linear programs (Lemma 3.13 of the paper), with
  frames indexed by rule markers and tail calls for the recursive atom of each linear rule.
* Hardness (`FCD.hard`): a first-order reduction from SUCCINCT-REACH, writing a linear program
  over the word `[0]` that simulates the transition system (in the spirit of Lemma 3.15).
-/

theorem main : MainStatement := ⟨FCD.member, FCD.hard⟩
