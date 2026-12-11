import Problem
import Coding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
open Turing.MultiTapeTM Problem
-- expect: function
/-! A recursion that concatenates the codes of the subterms. -/
namespace Spec
def tmTo : Tm → List (ℕ ⊕ ℕ)
  | .var n => [.inl n]
  | .app f a b => .inr f :: (tmTo a ++ tmTo b)
def enc : Instance ↪ List Bool := ⟨fun i => (encPair encNat (encPair (encList encNat) (encPair (encList encNat) (encPair (encList (encSum encNat encNat)) (encList encNat))))) ((fun i => (i.n, i.edges.sort (· ≤ ·), i.word, tmTo i.t, List.ofFn i.f)) i), sorry⟩
end Spec
