import Problem
import Coding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
open Turing.MultiTapeTM Problem
-- expect: unused
/-! A value matched twice in one case analysis, its branches told apart by form
but writing nothing of the second copy. -/
namespace Spec
def enc : (Bool × ℕ) ↪ List Bool :=
  ⟨fun p => (encPair encNat encNat) (p.2, match p.1, p.1 with
    | true, _ => 0
    | false, _ => 1), sorry⟩
end Spec
