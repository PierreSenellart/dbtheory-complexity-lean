import Spec
import Proof.Main

/-!
# Proof of Theorem 14

`MainStatement` is proved by a polynomial-time reduction from positive exact-three
one-in-three SAT (`Cslib.Complexity.PositiveOneInExactThreeSAT`, NP-hard in the library);
see `Proof/Construction.lean` for the construction and `Proof/NOTES.md` for how it relates to
the paper's proof.
-/

theorem main : MainStatement := Thm14.mainStatement
