import Proof.Defs

/-!
# Characterization of the interpreted structure
-/

namespace KMSR

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {m : ℕ} {A : Type} [Language.graph.Structure A] [LinearOrder A]

omit [Language.graph.Structure A] [LinearOrder A] in
theorem eta2 (w : Fin 2 → A) : ![w 0, w 1] = w := by
  ext i
  fin_cases i <;> rfl

theorem msDim_iff (p : (interp m).Map A) : MSDim p ↔ DimS p.1 p.2 := by
  show RelMap msDim ![p] ↔ _
  rw [FOInterpretation.relMap_map]
  simp only [interp]
  rw [realize_dimF]
  simp [eta2]

theorem msPos_iff (p : (interp m).Map A) : MSPos p ↔ PosS p.1 p.2 := by
  show RelMap msPos ![p] ↔ _
  rw [FOInterpretation.relMap_map]
  simp only [interp]
  rw [realize_posF]
  simp [eta2]

theorem msNeg_iff (p : (interp m).Map A) : MSNeg p ↔ NegS p.1 p.2 := by
  show RelMap msNeg ![p] ↔ _
  rw [FOInterpretation.relMap_map]
  simp only [interp]
  rw [realize_negF]
  simp [eta2]

theorem msInX_iff (p : (interp m).Map A) : MSInX p ↔ InXS p.1 p.2 := by
  show RelMap msInX ![p] ↔ _
  rw [FOInterpretation.relMap_map]
  simp only [interp]
  rw [realize_inXF]
  simp [eta2]

theorem msXbit_iff (p : (interp m).Map A) : ¬ MSXbit p := by
  show ¬ RelMap msXbit ![p]
  rw [FOInterpretation.relMap_map]
  simp [interp]

theorem msLen_iff (p c : (interp m).Map A) : MSLen p c ↔ DimS c.1 c.2 := by
  show RelMap msLen ![p, c] ↔ _
  rw [FOInterpretation.relMap_map]
  simp only [interp]
  rw [realize_dimF]
  simp [eta2]

theorem msBit_iff (p c : (interp m).Map A) : MSBit p c ↔ BitS p.1 p.2 c.1 c.2 := by
  show RelMap msBit ![p, c] ↔ _
  rw [FOInterpretation.relMap_map]
  simp only [interp]
  rw [realize_bitF]
  simp [eta2]

theorem msDim_iff' (t : KT m) (w : Fin 2 → A) :
    MSDim (A := (interp m).Map A) (t, w) ↔ DimS t w := msDim_iff _
theorem msPos_iff' (t : KT m) (w : Fin 2 → A) :
    MSPos (A := (interp m).Map A) (t, w) ↔ PosS t w := msPos_iff _
theorem msNeg_iff' (t : KT m) (w : Fin 2 → A) :
    MSNeg (A := (interp m).Map A) (t, w) ↔ NegS t w := msNeg_iff _
theorem msInX_iff' (t : KT m) (w : Fin 2 → A) :
    MSInX (A := (interp m).Map A) (t, w) ↔ InXS t w := msInX_iff _
theorem msBit_iff' (t : KT m) (w : Fin 2 → A) (t' : KT m) (w' : Fin 2 → A) :
    MSBit (A := (interp m).Map A) (t, w) (t', w') ↔ BitS t w t' w' := msBit_iff _ _

end KMSR
