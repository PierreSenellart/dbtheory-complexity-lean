import Problem
import Coding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
open Turing.MultiTapeTM Problem
-- expect: unused
/-! A recursion that uses only a part of the result of a recursive call. -/
namespace Spec
def part : Tm → ℕ ⊕ (ℕ × List ℕ)
  | .var n => .inl n
  | .app f a b => .inr (f, (match part a with | .inl n => [n] | .inr p => p.2))
def enc : Instance ↪ List Bool := ⟨fun i => (encPair encNat (encPair (encList encNat) (encPair (encList encNat) (encPair (encSum encNat (encPair encNat (encList encNat))) (encList encNat))))) ((fun i => (i.n, i.edges.sort (· ≤ ·), i.word, part i.t, List.ofFn i.f)) i), sorry⟩
end Spec
