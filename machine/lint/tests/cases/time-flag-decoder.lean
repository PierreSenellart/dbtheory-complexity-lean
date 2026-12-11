import Problem
import Coding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
open Turing.MultiTapeTM Problem
-- expect: function
-- expect-time: dec recursion
/-! A decoder with two recursive calls on one path. -/
namespace Spec
def code (l : List ℕ) : List Bool := l.flatMap fun n => List.replicate n true ++ [false]
def enc : List ℕ ↪ List Bool := ⟨code, sorry⟩
def slow : List Bool → ℕ
  | [] => 0
  | _ :: w => slow w + slow w
def dec (w : List Bool) : Option (List ℕ) := some [slow w]
theorem dec_enc : ∀ i, dec (enc i) = some i := sorry
end Spec
