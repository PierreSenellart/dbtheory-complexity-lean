import Spec
import Proof.Red

/-!
# Proposition 18, item 3 (safety): deciding safety of RA expressions is co-RE-hard

The proof follows the paper: an RA expression `L₀ × F`, where `L₀` is an external predicate,
is safe exactly when `F` is empty on every database. Here `F` is built from an arbitrary co-RE
problem `Q`: its complement is defined by an `∃SO[new]` kernel `φ`, and `F` is nonempty on some
database exactly when some finite extension of the instance satisfies `φ` (`Proof.sem_iff`). The
reduction (`Proof.red`) is a relativized first-order interpretation producing the word structure
that encodes this RA instance (`Proof.iso_encoding`).
-/

theorem main : MainStatement := main_proof
