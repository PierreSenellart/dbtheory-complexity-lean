import Spec
import Proof.Hard
import Proof.MemMain

/-!
# Proof of `MainStatement`

Corollary 4.7(2), second sentence, of "Query Repairs": ⪯^cod-generalization-verification is
DP-complete for a bounded number of input examples.

* Membership (`Spec.mem_DP`): for every bound `b`, a `Σ₁` sentence and a `Π₁` sentence whose
  conjunction defines `wellFormed b ⊓ problem b`. It rests on the characterization
  `Problem.isCodGeneralization_iff` (Theorem 4.4(1) together with the product characterization
  of most-specific fitting CQs): `q'` is a ⪯^cod-generalization for `(q, E)` iff it is a
  candidate, fits `E`, contains `q`, and the direct product of the canonical example of `q`
  with the positive examples maps to the canonical example of `q'`. With at most `b`
  examples, the product has polynomially many facts, and the homomorphism is guessed by a
  relation of arity at most `b + 2`.
* Hardness (`Hard.hard`): a first-order reduction from SAT-UNSAT, for the bound `1`.
-/

theorem main : MainStatement :=
  ⟨Spec.mem_DP, ⟨1, Hard.hard⟩⟩
