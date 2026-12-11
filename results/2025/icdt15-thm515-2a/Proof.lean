import Spec
import Proof.Hard
import Proof.Mem

/-!
# Theorem 5.15(2), first sentence: `⪯^edit-dist`-repair-existence is coNExpTime-complete

Following the proof of Theorem 5.17(1) of the full version:

* a repair exists iff some candidate fits (`Proof.isYes_iff`), and fitting is read on the
  structure through the product of the positive examples (`Proof.problem_iff_struct`);
* membership (`Proof.mem`): the absence of a fitting candidate is NP over an exponential
  expansion — guess a homomorphism of the most specific candidate into a negative example;
* hardness (`Proof.hard`): the library's NEXPTIME-complete wide tiling reduces to the
  complement, the product of one positive example per digit being the `2ⁿ × 2ⁿ` grid
  (the reduction behind [CD15], cited by the paper).
-/

theorem main : MainStatement := ⟨Proof.mem, Proof.hard⟩
