import Problem
import Coding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
open Turing.MultiTapeTM Problem
-- expect: function
/-! A sum of two parts of the instance. -/
namespace Spec
def enc : (ℕ × Finset ℕ × List ℕ × (Fin 3 → ℕ)) ↪ List Bool := ⟨fun i => (encPair encNat (encPair (encList encNat) (encPair (encList encNat) (encList encNat)))) ((fun i => (i.1 + i.2.2.1.length, i.2.1.sort (· ≤ ·), i.2.2.1, List.ofFn i.2.2.2)) i), sorry⟩
end Spec
