import Spec
import Proof.Final

/-- **Corollary 6** of the paper: MCS Counting is `#P`-complete, even on binary
strings (under one-call reductions, on well-formed structures). -/
theorem main : MainStatement := MCSProof.main
