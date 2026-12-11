import Spec
import Proof.Member
import Proof.Hard

/-!
# Corollary 4.3, item 2: `MA^Datalog_dec` and `MA^sp-Datalog_dec` are EXP-complete

* Membership (`ProofDL.mem_EXP`): a repair exists iff the answer tuple has an *abstract
  derivation* over a polynomial domain (`ProofDL.exists_iff_absDer`), with the facts around each
  node of the derivation tree fixed only on the values of the derived tuple and the constants.
  Such derivations, of depth bounded by `2 ^ poly`, are decided by a word game whose positions
  have polynomial length, played in alternating polynomial space; `APSPACE ⊆ EXP`.
* Hardness (`ProofDL.hard`): a problem decided in time `c₁ 2 ^ (n ^ d) + c₂` reduces to the
  instance whose Datalog program simulates the decider on the input for `2 ^ m` steps, with times
  and tape cells written in binary with `m` bits (`ProofSim.simProg`); the program uses no
  extensional predicate, so a repair exists iff the decider accepts.
-/

theorem main : MainStatement := fun q => ⟨ProofDL.mem_EXP q, ProofDL.hard q⟩
