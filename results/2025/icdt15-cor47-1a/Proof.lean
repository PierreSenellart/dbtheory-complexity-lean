import Spec
import Proof.Hard
import Proof.MemHom

/-!
# Corollary 4.7(1), first sentence: `⪯^cod`-generalization-existence is coNExpTime-complete

* Membership (`Proof.mem`): the complement is NP read over an exponential expansion whose points
  are the elements and facts of the direct product of the canonical example of the query with
  the positive examples; the certificate is a homomorphism of that product to a negative
  example (Theorem 4.4 and Corollary 4.5, via `Proof.isYes_iff`).
* Hardness (`Proof.hard`): a first-order reduction from the tiling of a `2ⁿ × 2ⁿ` square
  (`DescriptiveComplexity.WideTiling`, NEXPTIME-complete in the library) to the complement:
  the product of one positive example per digit is the grid, and it maps to the negative
  example exactly when the square can be tiled (`Proof.prodHom_iff_wideTiling`).
-/

theorem main : MainStatement := ⟨Proof.mem, Proof.hard⟩
