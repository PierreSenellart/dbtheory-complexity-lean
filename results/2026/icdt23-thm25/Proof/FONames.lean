import Proof.FORank

/-!
# Names and argument positions of the atoms

Every argument position in the domain carries a valid name (`name_valid`); the cell
coordinate of a `W`-atom is its last coordinate (`cellIdx_eq`), so the row condition does not
see it (`rowP_update`).
-/

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure ATMSpace

set_option linter.unusedSectionVars false

section Names

variable {A : Type} [LinearOrder A] (M : ATMData A) (m0 : A) (gOK : Prop)

theorem cellIdx_eq {a : AT} (h : a.pred = .W) : a.cellIdx.val = a.k := by
  cases a <;> simp [AT.pred] at h <;> rfl

theorem rowP_update {a : AT} (h : a.pred = .W) (c : Fin 4 → A) (p : A) :
    rowP M m0 gOK a (Function.update c a.cellIdx p) ↔ rowP M m0 gOK a c := by
  cases a <;> simp [AT.pred] at h <;> simp [rowP, AT.cellIdx, Function.update]

theorem zc_canon (k : ℕ) (d : Fin 4) (_ : k ≤ d.val) : zc m0 d = m0 := rfl

theorem c1_canon (x : A) (d : Fin 4) (hd : 1 ≤ d.val) : c1 m0 x d = m0 := by
  fin_cases d <;> simp at hd ⊢ <;> rfl

theorem c3_canon (x y z : A) (d : Fin 4) (hd : 3 ≤ d.val) : c3 m0 x y z d = m0 := by
  fin_cases d <;> simp at hd ⊢ <;> rfl

theorem name_valid {a : AT} {j : PJ} {c : Fin 4 → A} (h : DomS M m0 gOK (.pos a j) c) :
    ValidName M m0 (colOf a j).b (mkName m0 (colOf a j).src c) := by
  cases j with
  | fix k =>
    obtain ⟨hk, hrow, hcan⟩ := h
    have hc : ∀ d : Fin 4, a.k ≤ d.val → c d = m0 := hcan
    cases a <;> simp only [AT.pred, PredT.nFix] at hk <;> fin_cases k <;> simp at hk <;>
      simp [colOf, AT.col, AT.pred, PredT.nFix, tv, tel, tsp, tb, ValidName, nameRow, BT.k,
        VN.k, VN.tri, rowP, Ok3, mkName, csV, s0, s1, s3, s4, zc] at hrow ⊢ <;>
      (try refine ⟨?_, ?_⟩) <;> (try intro d hd) <;> (try fin_cases d) <;> simp_all
  | cell =>
    obtain ⟨hW, hrow, hcan⟩ := h
    cases a <;> simp [AT.pred] at hW <;>
      simp [colOf, AT.cellCol, tv, tel, ValidName, nameRow, BT.k, VN.k, VN.tri, rowP, Ok3,
        mkName, csV, s0, s1, s3, s4, zc] at hrow ⊢ <;>
      (try refine ⟨?_, ?_⟩) <;> (try intro d hd) <;> (try fin_cases d) <;> simp_all

end Names

end Proof
