import Spec
import Proof.Main

/-!
# Corollary 4.3, item 3: `MA^RA_dec` is undecidable (RE-hard)

Every `∃SO[new]`-definable problem reduces to `Spec.wellFormed ⊓ Spec.problem`
(`MAProof.reduction`), so the problem is RE-hard. See `Proof/Main.lean`.
-/

open DescriptiveComplexity in
theorem main : MainStatement := by
  unfold MainStatement
  exact (cofinalHard_iff (fun P => SigmaSONewDefinable P) _).mpr
    fun Q hQ => MAProof.reduction Q hQ
