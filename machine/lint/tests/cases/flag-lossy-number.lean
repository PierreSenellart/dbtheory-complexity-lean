import Problem
import Coding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
open Turing.MultiTapeTM Problem
-- expect: unused
/-! A number consumed by a case analysis that writes only whether it is zero. -/
namespace Spec
def enc : (ℕ × ℕ) ↪ List Bool :=
  ⟨fun p => (encPair encNat encNat) (p.1, match p.2 with | 0 => 0 | _ + 1 => 1), sorry⟩
end Spec
