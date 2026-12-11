import Proof.PolyTime

/-! The words written by `Spec.enc` for the gadget instances. -/

namespace Proof

open Turing.MultiTapeTM

lemma encFactSet_toFinset (l : List Problem.Fact) :
    Spec.encFactSet l.toFinset = encList encBits (mySort (l.map Spec.encFact)) := by
  change encList encBits (Spec.sortedCodes l.toFinset) = _
  rw [mySort_eq]
  congr 1
  unfold Spec.sortedCodes
  congr 1
  ext c; simp

variable {Q : Problem.CQ} (W : Witness Q)

theorem enc_inst (A : List (List Bool)) (m : ℕ) :
    Spec.enc (inst W (rst A m)) = encData (instData W A m) := by
  have h1 : (endoList W (rst A m)).map Spec.encFact = endoCodes W A m := by
    simp [endoList, endoCodes, rst, code, List.map_map, Function.comp_def]
  have h2 : (exoList W (rst A m)).map Spec.encFact = exoCodes W A m := by
    simp [exoList, exoCodes, rst, code, List.map_map, Function.comp_def, List.map_flatMap]
  simp only [Spec.enc, encOfEquiv_apply, encPair_apply, Spec.instanceEquiv, Equiv.coe_fn_mk,
    inst, instData, encData]
  rw [encFactSet_toFinset, encFactSet_toFinset, h1, h2]
  rfl

end Proof
