import Spec
import Proof.Final

/-!
# Corollary 11, proved

For each effect function `q`, #Knapsack — parsimoniously `#P`-hard in the library, hence one-call
`#P`-hard — reduces with one call to `(Spec.problem q).restrict (Spec.wfSentence q)`
(`Cor11.red`), so the latter is one-call `#P`-hard. The reductions follow the paper's proof of
Corollary 11 (through Theorem 9 and Lemma 10); see `Proof/Abstract.lean` for the gadget matrices.
-/

open DescriptiveComplexity

theorem main : MainStatement := fun q =>
  CountingClass.OneCallHard.of_oneCall (Cor11.red q)
    (oneCallHard_sharpP_of_parsimoniousHard sharpKnapsack_sharpP_parsimoniousHard)
