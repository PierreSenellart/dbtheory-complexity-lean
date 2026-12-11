import Spec
import Proof.Main

/-!
# Proposition 18, item 3 (testability): testability of RA expressions is co-RE-hard

Following the paper's proof, a satisfiability question is turned into testability of the
expression `E₁ × F`, where `E₁ = π₁(L)` (`L` binary, with only the trivial access pattern) is not
testable (item 1 of the proposition) and `F` is an RA expression without external predicates:
`E₁ × F` is testable iff `F` is empty on every database (`Proof.isYes_mkInst_iff`).

Here `F` is built, by a first-order reduction, from an arbitrary `∃SO[new]` definition of the
complement of a problem `Q`: `F` is the active-domain translation into RA of the first-order
kernel (`Proof.trans`), the relations of the input structure being constant relations
(`Proof.kernel_sat_iff`). The reduction writes the tree of `E₁ × F` as a structure
(`Proof.KSetup.interp`), checked node by node (`Proof.KSetup.treeDesc`).
-/

open DescriptiveComplexity

theorem main : MainStatement := by
  unfold MainStatement
  show CofinalHard (fun P => RE.Mem Pᶜ) _
  rw [cofinalHard_iff]
  intro L' _ Q hQ
  exact Proof.reduction Q hQ
