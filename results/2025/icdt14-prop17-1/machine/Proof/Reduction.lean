import Spec
import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

open Turing.MultiTapeTM Cslib.Complexity

namespace X3CRed

def elems (C : List (List ℕ)) : List ℕ := C.flatten.eraseDupsBy fun a b => decide (a = b)
def sets (C : List (List ℕ)) : List (List ℕ) := C.eraseDupsBy fun a b => decide (a = b)

def distM (C : List (List ℕ)) : List (List ℚ) :=
  ((elems C).map fun x => ((elems C).map fun y => if x = y then (0:ℚ) else 2) ++
      ((sets C).map fun S => if x ∈ S then (1:ℚ) else 2)) ++
  ((sets C).map fun S => ((elems C).map fun y => if y ∈ S then (1:ℚ) else 2) ++
      ((sets C).map fun T => if S = T then (0:ℚ) else 2))

def cellsL (C : List (List ℕ)) : List ℕ := List.range (elems C).length

open ComputableInPolyTime

theorem cElems : ComputableInPolyTime elems encNatSetList (encList encNat) := by
  unfold elems; fun_prop

theorem cSets : ComputableInPolyTime sets encNatSetList encNatSetList := by
  unfold sets; fun_prop

attribute [local fun_prop] cElems cSets

theorem cDist : ComputableInPolyTime distM encNatSetList (encList (encList encRat)) := by
  unfold distM; fun_prop

theorem cCellsU : ComputableInPolyTime cellsL encNatSetList (encList encUnary) := by
  unfold cellsL; fun_prop

theorem cCells : ComputableInPolyTime cellsL encNatSetList (encList encNat) := by
  have h := (ComputableInPolyTime.map (encA := encUnary) (encB := encNat) (f := fun n => n)
    ComputableInPolyTime.unary_to_binary).comp cCellsU
  simpa using h

def build (C : List (List ℕ)) : Problem.Instance := ⟨distM C, {0, 3}, cellsL C, 1⟩

theorem cBuild : ComputableInPolyTime build encNatSetList Spec.enc := by
  have h1 : ComputableInPolyTime (fun C => (distM C, ({0, 3} : Finset ℕ), cellsL C, (1:ℚ)))
      encNatSetList Spec.encFields := by
    exact cDist.prod ((ComputableInPolyTime.const _).prod (cCells.prod (ComputableInPolyTime.const _)))
  have h2 : ComputableInPolyTime
      (fun t : List (List ℚ) × Finset ℕ × List ℕ × ℚ =>
        (⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩ : Problem.Instance)) Spec.encFields Spec.enc :=
    ComputableInPolyTime.of_eq (fun _ => rfl)
  exact h2.comp h1


end X3CRed

namespace X3CRed
open ComputableInPolyTime

def trip (S : List ℕ) : Bool := (S.length == 3) && decide S.Nodup

def prep (C : List (List ℕ)) : List (List ℕ) :=
  if C.all trip then (if C.isEmpty then [[0, 1, 2]] else C) else ThreeExactCover.noInstance

def reduce (C : List (List ℕ)) : Problem.Instance := build (prep C)

theorem cTrip : ComputableInPolyTime trip (encList encNat) encBool := by
  unfold trip
  have h : ComputableInPolyTime (fun S : List ℕ => decide S.Nodup) (encList encNat) encBool :=
    decide_nodup (list := fun S => S) (ComputableInPolyTime.of_eq (fun _ => rfl))
  fun_prop

attribute [local fun_prop] cTrip

theorem cPrep : ComputableInPolyTime prep encNatSetList encNatSetList := by
  unfold prep; fun_prop

theorem cReduce : ComputableInPolyTime reduce encNatSetList Spec.enc :=
  cBuild.comp cPrep

end X3CRed
