import Spec
import Proof.Member
import Proof.HRed

/-!
# Theorem 5.4: deciding synchronous resets of timed CEA is PSPACE-complete

* Membership (`Proof.mem_PSPACE`): the complement is an SO(TC) walk guessing a
  pair of runs that agree on their outputs but not on their resets, over the
  region abstraction of the clock valuations.
* Hardness (`Proof.hard_PSPACE`): machine acceptance in bounded space reduces
  to the complement, via a timed CEA whose clocks hold the tape.
-/

theorem main : MainStatement := ⟨Proof.mem_PSPACE, Proof.hard_PSPACE⟩
