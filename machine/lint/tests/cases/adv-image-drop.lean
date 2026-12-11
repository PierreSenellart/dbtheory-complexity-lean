import Problem
import Coding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
open Turing.MultiTapeTM Problem
-- expect: unused
/-! The image of a finite set of pairs under the first projection: the second
components are not written. -/
namespace Spec
def enc : (Finset (ℕ × ℕ)) ↪ List Bool :=
  ⟨fun s => (encList encNat) ((s.image fun p => p.1).sort (· ≤ ·)), sorry⟩
end Spec
