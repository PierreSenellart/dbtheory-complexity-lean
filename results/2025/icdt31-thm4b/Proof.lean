import Spec
import Proof.Member
import Proof.Hard

/-!
# Theorem 4 (second claim): answering linear datalog^○◇ queries is NL-complete

* Membership (`Proof.mem_NL`): for every linear query, an FO(TC) walk (`Proof.walk`)
  decides the answering problem. It converts the binary timestamps into a time point
  (Horner's scheme, `Proof.ConvF`), then searches for an entailment sequence of the
  paper within a window of polynomial size around `tem(D)`, which suffices by the
  loop-removal argument of the paper (`Proof.pump_upper`, `Proof.derivable_window`).
* Hardness (`Proof.hard_NL`): REACH reduces to the linear monadic query
  `P(x) ← T(x)`, `P(x) ← E(x, y) ∧ P(y)`, `G() ← S(x) ∧ P(x)`.
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  ⟨Proof.mem_NL, ⟨Proof.q0, Proof.hard_NL⟩⟩
