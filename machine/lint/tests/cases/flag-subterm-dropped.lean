import Problem
import Coding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
open Turing.MultiTapeTM Problem
-- expect: unused
/-! A recursion that leaves out the subterms. -/
namespace Spec
def top : Tm → ℕ ⊕ ℕ
  | .var n => .inl n
  | .app f _ _ => .inr f
def enc : Instance ↪ List Bool := ⟨fun i => (encPair encNat (encPair (encList encNat) (encPair (encList encNat) (encPair (encSum encNat encNat) (encList encNat))))) ((fun i => (i.n, i.edges.sort (· ≤ ·), i.word, top i.t, List.ofFn i.f)) i), sorry⟩
end Spec
