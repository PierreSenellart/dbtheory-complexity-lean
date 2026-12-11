import Problem
import Coding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
open Turing.MultiTapeTM Problem
-- expect: unused
/-! A case analysis whose branches write the same thing: the Boolean is "used"
but not written. On a type where it is determined by the rest (the unique
satisfying assignment of a formula, say), the encoding is injective, and
decoding is a search. -/
namespace Spec
def enc : (ℕ × Bool) ↪ List Bool :=
  ⟨fun p => (encPair encNat encUnit) (p.1, match p.2 with | true => () | false => ()), sorry⟩
end Spec
