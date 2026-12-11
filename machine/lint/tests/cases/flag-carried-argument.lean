import Problem
import Coding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
open Turing.MultiTapeTM Problem
-- expect: recursion
/-! A recursion that writes in front of an argument carried along: a concatenation. -/
namespace Spec
def wr : Tm → List (ℕ ⊕ ℕ) → List (ℕ ⊕ ℕ)
  | .var n, rest => .inl n :: rest
  | .app f a b, rest => .inr f :: wr a (wr b rest)
def enc : Instance ↪ List Bool := ⟨fun i => (encPair encNat (encPair (encList encNat) (encPair (encList encNat) (encPair (encList (encSum encNat encNat)) (encList encNat))))) ((fun i => (i.n, i.edges.sort (· ≤ ·), i.word, wr i.t [], List.ofFn i.f)) i), sorry⟩
end Spec
