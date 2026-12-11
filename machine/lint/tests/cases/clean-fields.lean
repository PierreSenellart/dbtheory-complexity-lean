import Problem
import Coding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
open Turing.MultiTapeTM Problem
-- expect: clean
/-! Fields, a sorted finite set, a map over a list, and the values of a function. -/
namespace Spec
def enc : (ℕ × Finset ℕ × List ℕ × (Fin 3 → ℕ)) ↪ List Bool := ⟨fun i => (encPair encNat (encPair (encList encNat) (encPair (encList (encPair encNat encUnit)) (encList encNat)))) ((fun i => (i.1, i.2.1.sort (· ≤ ·), i.2.2.1.map fun x => (x, ()), List.ofFn i.2.2.2)) i), sorry⟩
end Spec
