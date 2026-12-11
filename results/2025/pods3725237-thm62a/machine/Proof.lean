import Spec
import Proof.PolyTime.Eq

/-!
# Theorem 6.2: the minimization problem for CRPQs is EXPSPACE-hard

The proof follows the paper (Proposition 6.1 and the proof of Theorem 6.2), with the
EXPSPACE-hardness of the restricted containment problem proved from scratch for the library's
multi-tape machines:
* `Proof.CRPQ`: the reduction of Theorem 6.2 (`Proof.isYes_delta_iff`).
* `Proof.Succinct.*`: succinct encodings of exponentially long tables by words, and the patterns
  `K`, `Lⱼ` (`Proof.Sys.exists_word_iff_valid`), playing the role of Proposition 6.1.
* `Proof.Machine.*`: the tables of the runs of multi-tape machines (`Proof.TM.exists_valid_iff`).
* `Proof.Final`, `Proof.Main`: the instance built from a machine and its correctness.
* `Proof.PolyTime.*`: the reduction is computable in polynomial time.
-/

theorem main : MainStatement :=
  Proof.main_of_polytime fun tm K c => Proof.redInstance_polyTime tm K c
