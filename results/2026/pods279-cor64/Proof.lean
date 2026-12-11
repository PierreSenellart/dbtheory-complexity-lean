import Spec
import Proof.Member
import Proof.HardMain

/-!
# Corollary 6.4: the evaluation problem for PGQext is NL-complete (data complexity)

* Membership (`PGQ.mem_NL`) follows the paper's proof of Theorem 6.1 / Lemma 9.3: every
  well-formed PGQext query is translated, constructor by constructor, into nested FO(TC)
  over the encoding of the database (relations decided by walks, `Proof.Dec`), which is in
  NL.
* Hardness (`PGQ.Hard.hard`): REACH reduces, by a relativized ordered first-order reduction,
  to the evaluation of the fixed query `(x)⟨0(x)⟩ ->* (y)⟨1(y)⟩` over `pgViewext`.
-/

theorem main : MainStatement :=
  ⟨fun q => PGQ.mem_NL q, ⟨PGQ.Hard.ph, PGQ.Hard.hard⟩⟩
