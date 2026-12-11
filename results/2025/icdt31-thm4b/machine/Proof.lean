import Spec
import Proof.Upper
import Proof.HardWriter
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness

/-!
# Answering linear datalog^○◇ queries is NL-complete (data complexity)

* Membership (`Proof.upper`): following the proof of Theorem 4 (and Lemma 22 of the full
  version), entailment is reachability of an initialization node in the derivation graph of the
  linear program, which can be restricted to timestamps in a window of polynomial size around the
  data (`Proof.der_iff_window`, by the loop-removal argument `Proof.Window.window`). This bounded
  reachability is defined by an FO(TC) sentence over the token structure of the encoded instance,
  which a finite-state transducer computes from `Spec.enc` (`Proof.mem_NL_of_def`); FO(TC) model
  checking is in `NL`.
* Hardness: the query `G(x) ← O E(x, y) ∧ G(y)`, `G(x) ← O T(x)` (`O` ∈ {◇, ◇⁻, nothing})
  decides directed reachability (`Proof.hardInst_iff`), and the reduction from `STCON` is computed
  by a counter program in logarithmic space (`Proof.computableInLogSpace_hardInst`).
-/

open Cslib.Complexity in
theorem main : MainStatement :=
  ⟨fun q => Proof.upper q,
    ⟨Proof.param0, STCON.logSpaceHard.trans
      ⟨Proof.hardInst, Proof.computableInLogSpace_hardInst,
        fun I => (Proof.hardInst_iff I).symm⟩⟩⟩
