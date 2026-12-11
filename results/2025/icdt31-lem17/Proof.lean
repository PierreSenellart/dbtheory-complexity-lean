import Spec
import Proof.Main

open DescriptiveComplexity

/-- **Lemma 17**: deciding boundedness of connected linear monadic queries in plain datalog
is PSPACE-hard. By a relativized ordered first-order reduction from deterministic
space-bounded machine acceptance (`Proof.reduction`), following the paper: the program
slides a finger along an encoding of the computation, looking for a wrong window. -/
theorem main : MainStatement :=
  PSPACE.hard_of_relOrderedReduction Proof.reduction dtmAcceptSpace_PSPACE_hard
