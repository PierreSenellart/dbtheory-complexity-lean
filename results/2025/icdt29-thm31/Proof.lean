import Spec
import Proof.MemberMain
import Proof.Hard

/-- Theorem 3.1 of the paper: the combined complexity of FC-Datalog model checking is
EXPTIME-complete. Membership is by an exponential expansion whose points are rule instances
and facts of the program, read as a GAME; hardness is by a first-order reduction from
alternating machine acceptance in bounded space, laying out an FC-Datalog program that
simulates the machine. -/
theorem main : MainStatement := ⟨FCD.mem_EXPTIME, FCD.hard_EXPTIME⟩
