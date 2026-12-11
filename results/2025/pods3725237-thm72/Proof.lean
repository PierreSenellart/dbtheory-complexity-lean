import Spec
import Proof.Main

open DescriptiveComplexity in
theorem main : MainStatement := by
  intro q
  apply VM.hard_of_compl
  exact EXPSPACE.hard_of_orderedReduction (VM.reduction q) wideCorridor_EXPSPACE_hard
