import Spec
import Proof.HardInterp
import Proof.Membership

/-!
# Theorem 4, first claim: answering datalog^○◇ queries is PSPACE-complete

* Membership (`Mem.mem`): for every query, the complement of the answering
  problem is defined in SO(TC) by a walk guessing an ultimately periodic
  countermodel frame by frame (the polynomial-space satisfiability check of the
  paper, made explicit), and PSPACE is closed under complement.
* Hardness (`Hard.hard`): a fixed query simulates a deterministic space-bounded
  Turing machine given in the database, whose rigid facts are asserted at the
  first time point and read with `◇⁻` later on.
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  ⟨fun q => Mem.mem q, ⟨Hard.qp, Hard.hard⟩⟩
