import Spec
import Proof.MemKernel
import Proof.Hard.Main

/-!
# Corollary 4.7(2), first sentence: ⪯^cod-generalization-verification is NExpTime-complete,
even for inputs consisting of positive examples only.

* Membership (`Member.mem_NEXPTIME`): the yes-instances are characterized on the structure
  (`Char.holds_iff`, through Theorem 4.4(1) of the paper, `Core.isCodGeneralization_iff`) as
  first-order conditions plus a homomorphism from the product `e_q × Π E⁺` into the candidate;
  this is an `∃SO` sentence over the exponential expansion whose points are the binary
  relations on the structure.
* Hardness (`HMain.hard`): a first-order reduction from the wide tiling (the `2ⁿ × 2ⁿ` tiling
  problem, NEXPTIME-complete in the library) through the product homomorphism problem.
-/

theorem main : MainStatement := ⟨Member.mem_NEXPTIME, HMain.hard⟩
