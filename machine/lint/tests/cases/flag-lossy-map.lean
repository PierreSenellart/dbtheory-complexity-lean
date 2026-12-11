import Problem
import Coding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
open Turing.MultiTapeTM Problem
-- expect: unused
/-! The same over a list: only the length of the list of Booleans is written. -/
namespace Spec
def enc : (ℕ × List Bool) ↪ List Bool :=
  ⟨fun p => (encPair encNat (encList encUnit))
    (p.1, p.2.map fun b => match b with | true => () | false => ()), sorry⟩
end Spec
