import Spec
import Proof.Reduction
import Proof.Correct

open Cslib.Complexity in
theorem main : MainStatement :=
  ⟨(2 : ℕ), SATUNSAT_dpComplete.2.trans
    ⟨Proof.reduce, Proof.poly_reduce, fun p => (Proof.isYes_reduce_iff p).symm⟩⟩
