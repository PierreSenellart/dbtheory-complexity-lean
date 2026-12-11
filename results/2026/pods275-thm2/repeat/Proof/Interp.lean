import Proof.DefRel
import DescriptiveComplexity.Problems.FinSat
import DescriptiveComplexity.RelComposition

/-!
# The reduction from FINSAT to the complement of the containment problem
-/

namespace Proof

open Problem DescriptiveComplexity FinSat FirstOrder Language

/-- The variables of the coordinates of the argument `i` of a relation. -/
abbrev cv {n : ℕ} (i : Fin n) : Fin 10 → Fin n × Fin 10 := fun j => (i, j)

/-- The defining formulas of the relations of the output. -/
noncomputable def relF : ∀ {n : ℕ}, Spec.L.Relations n → (Fin n → OT) → LO.Formula (Fin n × Fin 10)
  | _, .small, ts => (Defin.const (α := Fin 1 × Fin 10) (∃ t, ts 0 = .cq t)).formula
  | _, .big, ts => (Defin.const (α := Fin 1 × Fin 10) (ts 0 = .big)).formula
  | _, .atom, ts => (Defin.atomD (ts 0) (ts 1) (cv 0) (cv 1)).formula
  | _, .pos, ts => (Defin.const (α := Fin 1 × Fin 10) (ts 0).isPos).formula
  | _, .lt, ts => (Defin.ltD (ts 0) (ts 1) (cv 0) (cv 1)).formula
  | _, .relBit, ts => (Defin.relBitD (ts 0) (ts 1) (cv 0) (cv 1)).formula
  | _, .var, ts => (Defin.kindD (ts 0) (ts 1) (cv 0) (cv 1) 0).formula
  | _, .cnst, _ => (Defin.const (α := Fin 2 × Fin 10) False).formula
  | _, .mars, ts => (Defin.kindD (ts 0) (ts 1) (cv 0) (cv 1) 1).formula
  | _, .venus, ts => (Defin.kindD (ts 0) (ts 1) (cv 0) (cv 1) 2).formula
  | _, .argBit, ts => (Defin.argBitD (ts 0) (ts 1) (ts 2) (cv 0) (cv 1) (cv 2)).formula

/-- The interpretation. -/
noncomputable def interp : RelFOInterpretation LO Spec.L OT 10 where
  relFormula R ts := relF R ts
  domFormula t := (Defin.outDomR t).formula

section Iso

variable (A : Type) [Language.finsat.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

theorem interp_dom (x : OT × (Fin 10 → A)) :
    (interp.domFormula x.1).Realize x.2 ↔ OutDom (amin A) x :=
  ((Defin.outDomR x.1).realize A x.2).trans (outDomR_iff _ _)

/-- The interpreted structure is the output structure. -/
noncomputable def isoOut : interp.MapRel A ≃[Spec.L] Out A where
  toFun x := ⟨x.1, (interp_dom A x.1).mp x.2⟩
  invFun y := ⟨y.1, (interp_dom A y.1).mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_fun' f := isEmptyElim f
  map_rel' {n} R xs := by
    rw [RelFOInterpretation.relMap_mapRel]
    change outRel A R _ ↔ (relF R fun i => (xs i).1.1).Realize fun p => (xs p.1).1.2 p.2
    cases R <;> simp only [relF] <;> rw [Defin.realize]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [outRel, TSpec.kind_zero]; rfl
    · simp only [outRel]
    · simp only [outRel, TSpec.kind_one]; rfl
    · simp only [outRel, TSpec.kind_two]; rfl
    · rw [argBitF_iff _ _ _ _ _ _ _ ((interp_dom A (xs 0).1).mp (xs 0).2)]
      rfl

end Iso

end Proof
