import Spec
import Proof.Trans
import Proof.Reduction
import Proof.WellFormed
import Proof.Primrec
import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# Proposition 18, item 3 (safety): safety of RA expressions is undecidable

Following the paper: for an RA expression `F` without external predicates, `E0 × F` is safe
iff `F` is empty on every database, and emptiness of RA expressions on all (finite) databases is
undecidable. The latter is obtained here from Trakhtenbrot's theorem
(`Cslib.Logic.FO.RawFormula.not_computablePred_finSat`) through the standard translation of
first-order formulas into RA (`Proof.trans`, correctness `Proof.mem_trans`):
`Proof.inst φ` is a well-formed instance (`Proof.wellFormed_inst`), safe iff `φ` has no finite
model (`Proof.isSafe_inst_iff`), and `φ ↦ Proof.inst φ` is primitive recursive
(`Proof.primrec_inst`).
-/

open Cslib.Logic.FO

theorem isYes_inst_iff (φ : RawFormula) : Problem.IsYes (Proof.inst φ) ↔ ¬ φ.FinSat :=
  ⟨fun h => (Proof.isSafe_inst_iff φ).1 h.2,
    fun h => ⟨Proof.wellFormed_inst φ, (Proof.isSafe_inst_iff φ).2 h⟩⟩

theorem main : MainStatement := fun h =>
  RawFormula.not_computablePred_finSat <|
    ((h.comp Proof.primrec_inst.to_comp).not).of_eq fun φ => by
      rw [isYes_inst_iff, not_not]
