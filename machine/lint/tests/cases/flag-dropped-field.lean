import Problem
import Coding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
open Turing.MultiTapeTM Problem
-- expect: unused
/-! Three fields of the instance are not written. -/
namespace Spec
def enc : Instance ↪ List Bool := ⟨fun i => (encPair encNat (encList encNat)) ((fun i => (i.n, i.word)) i), sorry⟩
end Spec
