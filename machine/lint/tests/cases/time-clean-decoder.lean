import Problem
import Coding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
open Turing.MultiTapeTM Problem
-- expect: function
-- expect-time: clean
/-! A code written with a concatenation, and a decoder that reads the word in one pass. -/
namespace Spec
def code (l : List ℕ) : List Bool := l.flatMap fun n => List.replicate n true ++ [false]
def enc : List ℕ ↪ List Bool := ⟨code, sorry⟩
def read : List Bool → ℕ → List ℕ
  | [], _ => []
  | true :: w, k => read w (k + 1)
  | false :: w, k => k :: read w 0
def dec (w : List Bool) : Option (List ℕ) := some (read w 0)
theorem dec_enc : ∀ i, dec (enc i) = some i := sorry
end Spec
