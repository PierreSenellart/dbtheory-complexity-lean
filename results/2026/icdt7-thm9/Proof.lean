import Spec
import Proof.Main

/-!
# Proof of Theorem 9 (for the uniform distribution on `{0,1}^m`)

The paper reduces the counting knapsack problem (subsets of total weight *at most* a bound)
to `PREC⟨rSum⟩` with the matrix of Lemma 10. The library's `#P`-complete #Knapsack counts
subsets of weight *exactly* the target, so the reduction here (`sharpKnapsack_oneCall_prec`,
in `Proof/Main.lean`) packs the two counts `#{S : w(S) < T}` and `#{S : w(S) = T}` into one
answer of the oracle, the second as its remainder modulo `2 ^ (2 |A|)`, and reads it off with
the post-processing term. See `Proof/Interp.lean` for the matrix that is built.
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  CountingClass.OneCallHard.of_oneCall sharpKnapsack_oneCall_prec
    (oneCallHard_sharpP_of_parsimoniousHard sharpKnapsack_sharpP_parsimoniousHard)
