import Problem
import Coding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
open Turing.MultiTapeTM Problem
-- expect: recursion
/-! A recursion that ends with a parameter of the definition: a concatenation. -/
namespace Spec
def pre (rest : List ℕ) : List ℕ → List ℕ
  | [] => rest
  | x :: xs => x :: pre rest xs
def enc : (ℕ × Finset ℕ × List ℕ × (Fin 3 → ℕ)) ↪ List Bool := ⟨fun i => (encPair encNat (encPair (encList encNat) (encList encNat))) ((fun i => (i.1, pre i.2.2.1 (i.2.1.sort (· ≤ ·)), List.ofFn i.2.2.2)) i), sorry⟩
end Spec
