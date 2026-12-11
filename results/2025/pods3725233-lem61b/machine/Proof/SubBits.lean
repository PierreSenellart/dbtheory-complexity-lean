import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

open Turing.MultiTapeTM ComputableInPolyTime

namespace RawCheck
open Spec

def subBits (x y : List Bool) : Bool := (List.zipWith (fun a b => !a || b) x y).all (fun b => b)

theorem subBits_poly : ComputableInPolyTime (fun p : List Bool × List Bool => subBits p.1 p.2)
    (encPair encBits encBits) encBool := by
  unfold subBits
  exact bitsAllWithInput (bitsZipWith _) (by fun_prop)

@[fun_prop]
theorem subBits' {γ : Type} {encIn : γ ↪ List Bool} {left right : γ → List Bool}
    (hl : ComputableInPolyTime left encIn encBits) (hr : ComputableInPolyTime right encIn encBits) :
    ComputableInPolyTime (fun a => subBits (left a) (right a)) encIn encBool :=
  subBits_poly.comp (hl.prod hr)

end RawCheck
