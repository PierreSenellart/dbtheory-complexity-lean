import Spec
import Proof.Hard.Main
import Proof.Mem.Main

/-!
# Theorem 5.15(1): edit-dist-bounded-fitting-existence is `Σᵖ₂`-complete

* Membership (`EDF.mem_sigmaP2`): a `Σ₂` second-order sentence guesses a core `C₁` of the query
  and a core `Q` at edit distance at most `d` that maps to the positive examples, and
  universally refutes homomorphisms from `Q` to the negative examples and non-surjective
  endomorphisms of `C₁` and `Q` (the algorithm of the paper's upper bound).
* Hardness (`EDF.sigmaP2_hard`): an ordered first-order reduction from `QBF 2` to the Boolean
  case of the problem (the empty query `q∅`), that is, to size-bounded fitting existence, as in
  the paper's lower bound; the reduction to size-bounded fitting existence is built here.
-/

theorem main : MainStatement := ⟨EDF.mem_sigmaP2, EDF.sigmaP2_hard⟩
