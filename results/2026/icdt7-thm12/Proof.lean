import Spec
import Proof.Reduction

/-!
# Proof of Theorem 12

The reduction (`Proof/Reduction.lean`) follows Lemma 14 of the paper, from counting the models
of a positive CNF formula, here the positive 2-CNF formula of the edges of a graph (counting its
vertex covers, one-call `#P`-hard in the library).
-/

theorem main : MainStatement := thm12
