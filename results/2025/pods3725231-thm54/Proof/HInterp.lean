import Proof.HForm
import Proof.HWF
import DescriptiveComplexity.Relativized

/-!
# Hardness: the output structure is first-order interpretable

A relativized interpretation of dimension `5` over the tags `HT` whose
relativized structure is `L`-isomorphic to `OU A`.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false

open Classical

/-- The `i`-th argument tuple. -/
def arg {n : ℕ} (i : Fin n) : Fin 5 → Fin n × Fin 5 := fun j => (i, j)

/-- The defining formulas of the relations. -/
noncomputable def relF : ∀ {n : ℕ}, Rel n → (Fin n → HT) → LT.Formula (Fin n × Fin 5)
  | _, .lt, ts => if htR (ts 0) < htR (ts 1) then ⊤ else fIf (ts 0 = ts 1) (fLexLt (arg 0) (arg 1))
  | _, .kind k, ts => fIf (kindT (ts 0) = k) ⊤
  | _, .state, ts => fIf (∃ i, ts 0 = .idx i) ⊤
  | _, .var, ts => fIf (∃ i, ts 0 = .idx i) ⊤
  | _, .clock, ts => fIf (∃ i, ts 0 = .idx i) ⊤
  | _, .init, ts => fIf (ts 0 = .idx .init) ⊤
  | _, .final, _ => ⊥
  | _, .src, ts => Formula.iSup fun k => fIf (ts 0 = .tr k) (fSrcR k (arg 0) (ts 1) (arg 1))
  | _, .dst, ts => Formula.iSup fun k => fIf (ts 0 = .tr k) (fDstR k (arg 0) (ts 1) (arg 1))
  | _, .label, ts => Formula.iSup fun k =>
      fIf (ts 0 = .tr k ∧ k ≠ .g1 ∧ k ≠ .g2 ∧ ts 1 = .idx (.v k)) (fEqT (arg 1) (arg 0))
  | _, .reset, ts => Formula.iSup fun k => fIf (ts 0 = .tr k) (fResetR k (arg 0) (ts 1) (arg 1))
  | _, .pRoot, ts => Formula.iSup fun k =>
      fIf (ts 0 = .tr k ∧ ts 1 = .pn k) (fEqT (arg 1) (arg 0))
  | _, .gRoot, ts => Formula.iSup fun k =>
      fIf (ts 0 = .tr k ∧ ts 1 = .gn k 0) (fEqT (arg 1) (arg 0))
  | _, .left, ts => Formula.iSup fun k =>
      fIf (ts 0 = .gn k 0 ∧ ts 1 = .gn k 1) (fEqT (arg 1) (arg 0))
  | _, .right, ts => Formula.iSup fun k =>
      fIf (ts 0 = .gn k 0 ∧ ts 1 = .gn k 2) (fEqT (arg 1) (arg 0))
  | _, .aclock, ts => Formula.iSup fun k =>
      fIf (isTM k ∧ ((ts 0 = .gn k 1 ∧ ts 1 = .idx .w) ∨ (ts 0 = .gn k 2 ∧ ts 1 = .idx .z)))
        (fSlotOf k (arg 0) (arg 1 0) (arg 1 1) ⊓ fTail2 (arg 1))
  | _, .op c, ts => fIf (∃ k, isTM k ∧ ((ts 0 = .gn k 1 ∧ c = .eq) ∨
      (ts 0 = .gn k 2 ∧ c = if bit1 k then .eq else .gt))) ⊤
  | _, .neg, _ => ⊥
  | _, .idBit, _ => ⊥
  | _, .numBit, ts => fIf (∃ k, isTM k ∧ (ts 0 = .gn k 1 ∨ ts 0 = .gn k 2) ∧ ts 1 = .idx .init)
      (fAllMin (arg 1))
  | _, .denBit, ts => fIf (∃ k, isTM k ∧ (ts 0 = .gn k 1 ∨ ts 0 = .gn k 2) ∧ ts 1 = .idx .init)
      (fAllMin (arg 1))

/-- The interpretation. -/
noncomputable def hI : RelFOInterpretation LT L HT 5 where
  relFormula := relF
  domFormula t := fHDom t id

variable {A : Type} [Language.turing.Structure A] [LinearOrder A]

theorem realize_relF {n : ℕ} (R : Rel n) (xs : Fin n → OU A) :
    (relF R fun i => (xs i).1.1).Realize (fun p => (xs p.1).1.2 p.2) ↔ OURel R xs := by
  cases R
  case lt =>
    simp only [relF, OURel]
    split_ifs with h
    · simp [h]
    · simp [h, arg]
  all_goals simp [relF, OURel, arg, Formula.realize_iSup]
  all_goals first
    | (constructor
       · rintro ⟨⟨k, h⟩, e⟩; exact ⟨k, by tauto⟩
       · rintro ⟨k, h⟩; exact ⟨⟨k, by tauto⟩, by tauto⟩)
    | (constructor
       · rintro ⟨k, h⟩; exact ⟨k, by tauto⟩
       · rintro ⟨k, h⟩; exact ⟨k, by tauto⟩)

end Proof
