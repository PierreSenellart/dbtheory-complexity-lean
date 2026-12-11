import Proof.Struct

/-!
# The reduction from 3-dimensional matching: elementary facts on tags and tuples
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The tag of the element point of class `i`. -/
def eT : Fin 3 → RT := ![.ex, .ey, .ez]

/-- The tag of the cell of an element of class `i`. -/
def cT : Fin 3 → RT := ![.cx, .cy, .cz]

/-- The tag of the point holding the cells of a tag. -/
def vt : RT → RT
  | .cx => .ex
  | .cy => .ey
  | .cz => .ez
  | .c1 => .gp
  | .c2 => .gq
  | .c3 => .gq
  | _ => .ex

@[simp] theorem vt_cT (i : Fin 3) : vt (cT i) = eT i := by fin_cases i <;> rfl

theorem eT_inj {i j : Fin 3} : eT i = eT j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

theorem cT_inj {i j : Fin 3} : cT i = cT j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

@[simp] theorem eT_ne_tr (i : Fin 3) : eT i ≠ .tr := by fin_cases i <;> decide
@[simp] theorem eT_ne_gp (i : Fin 3) : eT i ≠ .gp := by fin_cases i <;> decide
@[simp] theorem eT_ne_gq (i : Fin 3) : eT i ≠ .gq := by fin_cases i <;> decide
@[simp] theorem tr_ne_eT (i : Fin 3) : .tr ≠ eT i := by fin_cases i <;> decide
@[simp] theorem gp_ne_eT (i : Fin 3) : .gp ≠ eT i := by fin_cases i <;> decide
@[simp] theorem gq_ne_eT (i : Fin 3) : .gq ≠ eT i := by fin_cases i <;> decide
@[simp] theorem eT_ne_cT (i j : Fin 3) : eT i ≠ cT j := by fin_cases i <;> fin_cases j <;> decide
@[simp] theorem c1_ne_cT (i : Fin 3) : .c1 ≠ cT i := by fin_cases i <;> decide
@[simp] theorem c2_ne_cT (i : Fin 3) : .c2 ≠ cT i := by fin_cases i <;> decide
@[simp] theorem c3_ne_cT (i : Fin 3) : .c3 ≠ cT i := by fin_cases i <;> decide
@[simp] theorem cT_ne_c1 (i : Fin 3) : cT i ≠ .c1 := by fin_cases i <;> decide
@[simp] theorem cT_ne_c2 (i : Fin 3) : cT i ≠ .c2 := by fin_cases i <;> decide
@[simp] theorem cT_ne_c3 (i : Fin 3) : cT i ≠ .c3 := by fin_cases i <;> decide

variable {A : Type} [Language.tripleSys.Structure A]

/-- The class `i` of the source. -/
def K (i : Fin 3) (a : A) : Prop := (![TSXEl, TSYEl, TSZEl] : Fin 3 → A → Prop) i a

@[simp] theorem K_zero (a : A) : K 0 a ↔ TSXEl a := Iff.rfl
@[simp] theorem K_one (a : A) : K 1 a ↔ TSYEl a := Iff.rfl
@[simp] theorem K_two (a : A) : K 2 a ↔ TSZEl a := Iff.rfl

/-- The constant tuple. -/
def cst (a : A) : Fin 3 → A := fun _ => a

omit [Language.tripleSys.Structure A] in
@[simp] theorem cst_apply (a : A) (j : Fin 3) : cst a j = a := rfl

omit [Language.tripleSys.Structure A] in
theorem cst_inj {a b : A} : cst a = cst b ↔ a = b :=
  ⟨fun h => congrFun h 0, fun h => h ▸ rfl⟩

omit [Language.tripleSys.Structure A] in
theorem diag_iff (x : Fin 3 → A) : Diag x ↔ x = cst (x 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    funext j
    fin_cases j
    · rfl
    · exact h1
    · exact h2
  · intro h
    exact ⟨congrFun h 1, congrFun h 2⟩

omit [Language.tripleSys.Structure A] in
theorem tuple_eq (y : Fin 3 → A) : y = ![y 0, y 1, y 2] := by
  funext j
  fin_cases j <;> rfl

omit [Language.tripleSys.Structure A] in
theorem tuple_ext {y y' : Fin 3 → A} (h0 : y 0 = y' 0) (h1 : y 1 = y' 1) (h2 : y 2 = y' 2) :
    y = y' := by
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

theorem cellL_iff (t : RT) (x : Fin 3 → A) :
    CellL t x ↔ (∃ i, t = cT i ∧ x = cst (x 0) ∧ K i (x 0)) ∨
      ((t = .c1 ∨ t = .c2 ∨ t = .c3) ∧ x = cst (x 0)) := by
  rw [← diag_iff]
  cases t <;> simp [CellL, cT, Fin.exists_fin_succ]

theorem ptL_iff (t : RT) (x : Fin 3 → A) :
    PtL t x ↔ (∃ i, t = eT i ∧ x = cst (x 0) ∧ K i (x 0)) ∨
      (t = .tr ∧ TSTrip (x 0) (x 1) (x 2) ∧ ∀ i, K i (x i)) ∨
      ((t = .gp ∨ t = .gq) ∧ x = cst (x 0)) := by
  rw [← diag_iff]
  cases t <;> simp [PtL, eT, Fin.exists_fin_succ, Fin.forall_fin_succ]

omit [Language.tripleSys.Structure A] in
theorem adjL_eT_iff (i : Fin 3) (t : RT) (x y : Fin 3 → A) :
    AdjL (eT i) t x y ↔ t = .tr ∧ x 0 = y i := by
  fin_cases i <;> cases t <;> simp [AdjL, eT]

omit [Language.tripleSys.Structure A] in
theorem adjL_gp_iff (t : RT) (x y : Fin 3 → A) : AdjL .gp t x y ↔ t = .gq ∧ x 0 = y 0 := by
  cases t <;> simp [AdjL]

omit [Language.tripleSys.Structure A] in
theorem adjL_gq_iff (t : RT) (x y : Fin 3 → A) : AdjL .gq t x y ↔ t = .gp ∧ x 0 = y 0 := by
  cases t <;> simp [AdjL]

omit [Language.tripleSys.Structure A] in
theorem valL_imp {t t' : RT} {x y : Fin 3 → A} (h : ValL t t' x y) : t' = vt t ∧ x 0 = y 0 := by
  cases t <;> cases t' <;> simp_all [ValL, vt]

theorem valL_vt {t : RT} {x : Fin 3 → A} (h : CellL t x) : ValL t (vt t) x x := by
  cases t <;> simp_all [CellL, ValL, vt]

theorem ptL_vt {t : RT} {x : Fin 3 → A} (h : CellL t x) : PtL (vt t) x := by
  cases t <;> simp_all [CellL, PtL, vt]

theorem diag_of_ptL_vt {t : RT} {x y : Fin 3 → A} (hc : CellL t x) (hp : PtL (vt t) y) :
    Diag y := by
  cases t <;> simp_all [CellL, PtL, vt]

end Proof
