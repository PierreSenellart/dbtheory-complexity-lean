import Spec
import Proof.UpperMain
import Proof.LowerMain

/-!
# Theorem 3.1: combined complexity of FC-Datalog is EXP-complete

* Upper bound (Lemma 3.2): `FCProof.Upper.mem_EXP`, the naive bottom-up evaluation, run on the
  instance padded to exponential length.
* Lower bound (Lemma 3.3): `FCProof.Lower.polyTimeHard`. The paper reduces from classical
  Datalog evaluation; since that problem is not available in the library, we instead reduce every
  `EXP` problem directly, simulating its exponential-time decider by an FC-Datalog program whose
  binary counters (time, head positions) are tuples of the factors `ε` and `0` of the word `0`,
  which is the standard proof of `EXP`-hardness of Datalog evaluation, transferred to FC-Datalog
  as in the paper.
-/

theorem main : MainStatement := ⟨FCProof.Upper.mem_EXP, FCProof.Lower.polyTimeHard⟩
