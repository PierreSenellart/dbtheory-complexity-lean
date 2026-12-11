import Problem
import Coding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
open Turing.MultiTapeTM Problem
-- expect: clean
/-! A structural recursion that uses each element once, and a case analysis. -/
namespace Spec
def unit : List ℕ → List (ℕ ⊕ ℕ)
  | [] => []
  | 0 :: xs => .inl 0 :: unit xs
  | (x + 1) :: xs => .inr x :: unit xs
def enc : (ℕ × Finset ℕ × List ℕ × (Fin 3 → ℕ)) ↪ List Bool := ⟨fun i => (encPair encNat (encPair (encList encNat) (encPair (encList (encSum encNat encNat)) (encList encNat)))) ((fun i => (i.1, i.2.1.sort (· ≤ ·), unit i.2.2.1, List.ofFn i.2.2.2)) i), sorry⟩
end Spec
