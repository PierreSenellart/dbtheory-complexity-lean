import Proof.BinNum

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The count of the output is the count of the abstract matrix

On a well-formed instance, the entries of the output are those of `valA spec w T H` for the
weights `w` of the items, the target `T` and `H = bigH A`, and its count is the abstract count.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

namespace Cor11

open Tg

variable {n : ℕ} {spec : Fin n → RowSpec} {sel : Fin n → Bool}
variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] [Finite A]

/-- The items of the instance. -/
abbrev Items (A : Type) [Language.binWeights.Structure A] : Type := {a : A // BWItem a}

/-- The number of a column: the weight of an item, the target, or `0`. -/
noncomputable def colNum (A : Type) [Language.binWeights.Structure A] : Tg n → A → ℕ
  | icol => fun a => BWWeight a
  | xcol => fun _ => BWTarget A
  | _ => fun _ => 0

/-- The entry of a row in a column tag, `0` outside the columns. -/
def entT (s : RowSpec) (c : Tg n) : Ent := (entOf s c).getD zE

omit [LinearOrder A] [Finite A] in
theorem binNum_false :
    binNum (BWLe (A := A)) BWPosn (fun _ => False) = 0 := by
  rw [binNum]
  simp

section Values

variable (a₀ : A) (h₀ : IsBot a₀)
include h₀

theorem binNum_denBit (x y : (interp n spec sel).MapRel A) (hx : (tg x).isRow = true)
    (hy : (tg y).isCol = true) :
    binNum (MXLe (A := (interp n spec sel).MapRel A)) MXPos (MXDenBit x y) = 1 := by
  rw [binNum_out a₀ h₀ _ True False (fun _ => False), binNum_false]
  · simp
  · intro q
    rw [mxDenBit_iff, mxPos_iff]
    constructor
    · rintro ⟨-, -, -, h⟩; exact Or.inl ⟨h, trivial⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩)
      · exact ⟨by rw [h]; rfl, hx, hy, h⟩
      · exact h.elim
      · exact h.elim

theorem binNum_numBit (x y : (interp n spec sel).MapRel A) (r : Fin n) (hx : tg x = row r)
    (hy : (tg y).isCol = true) :
    binNum (MXLe (A := (interp n spec sel).MapRel A)) MXPos (MXNumBit x y) =
      (entT (spec r) (tg y)).mag.val (colNum A (tg y) (pt y)) (bigH A) := by
  have he : entOf (spec r) (tg y) = some (entT (spec r) (tg y)) := by
    cases h : tg y <;> simp_all [isCol, entOf, entT]
  set e := entT (spec r) (tg y)
  classical
  rw [binNum_out a₀ h₀ _ (e.mag = .dbl1) (e.mag = .big)
    (fun b => (e.mag = .dbl ∨ e.mag = .dbl1) ∧
      ((tg y = icol ∧ BWBit (pt y) b) ∨ (tg y = xcol ∧ BWTgt b)))]
  · cases hm : e.mag
    · simp only [reduceCtorEq, false_or, false_and, if_false]
      rw [binNum_false]; rfl
    · simp only [reduceCtorEq, if_false, true_or, true_and, add_zero, zero_add, Mag.val]
      congr 1
      cases h : tg y <;> simp_all [isCol, colNum] <;> first | rfl | exact binNum_false
    · simp only [reduceCtorEq, if_true, if_false, or_true, true_and, add_zero, Mag.val]
      rw [add_comm]
      congr 2
      cases h : tg y <;> simp_all [isCol, colNum] <;> first | rfl | exact binNum_false
    · simp only [reduceCtorEq, false_or, false_and, if_false, if_true, zero_add, Mag.val]
      rw [binNum_false]; simp
  · intro q
    rw [mxNumBit_iff, mxPos_iff, hx]
    simp only [bitP, he]
    cases hm : e.mag <;> simp only [magP, dblP] <;> cases hq : tg q <;> simp [isPos]

theorem sVal_out (x y : (interp n spec sel).MapRel A) (r : Fin n) (hx : tg x = row r)
    (hy : (tg y).isCol = true) :
    sVal x y = (entT (spec r) (tg y)).val (colNum A (tg y) (pt y)) (bigH A) := by
  have hden : sInt (MXDenNeg x y) (MXDenBit x y) = 1 := by
    rw [sInt, if_neg (mxDenNeg_iff x y), binNum_denBit a₀ h₀ x y (by rw [hx]; rfl) hy]
    simp
  have hneg : MXNumNeg x y ↔ (entT (spec r) (tg y)).neg = true := by
    rw [mxNumNeg_iff, hx]
    cases h : tg y <;> simp_all [isCol, negP, entOf, entT]
  rw [sVal, hden, div_one, sInt, binNum_numBit a₀ h₀ x y r hx hy, Ent.val]
  by_cases h : (entT (spec r) (tg y)).neg = true
  · rw [if_pos (hneg.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hneg.mp h')), if_neg h]

/-- The row of index `r`. -/
def rowPt (r : Fin n) : Rows ((interp n spec sel).MapRel A) :=
  ⟨mk (row r) a₀ h₀, (mxRow_iff _).mpr rfl⟩

/-- The column of an item, or of `x`, `y`. -/
def colPt : Items A ⊕ Fin 2 → Cols ((interp n spec sel).MapRel A)
  | .inl i => ⟨mk icol i.1 i.2, (mxCol_iff _).mpr rfl⟩
  | .inr j => if j = 0 then ⟨mk xcol a₀ h₀, (mxCol_iff _).mpr rfl⟩
    else ⟨mk ycol a₀ h₀, (mxCol_iff _).mpr rfl⟩

omit [Finite A] in
theorem rowPt_bijective : Function.Bijective (rowPt (spec := spec) (sel := sel) a₀ h₀) := by
  constructor
  · intro r r' h
    have : (row r : Tg n) = row r' := congrArg (fun x : Rows _ => tg x.1) h
    injection this
  · rintro ⟨x, hx⟩
    rw [mxRow_iff] at hx
    cases h : tg x <;> simp_all [isRow]
    rename_i r
    refine ⟨r, Subtype.ext ?_⟩
    have hd := dom_pt x
    rw [h] at hd
    exact eq_of_bot (by show (row r : Tg n) = tg x; rw [h]) h₀ hd

omit [Finite A] in
theorem colPt_bijective : Function.Bijective (colPt (spec := spec) (sel := sel) a₀ h₀) := by
  constructor
  · intro c c' h
    have ht := congrArg (fun x : Cols _ => tg x.1) h
    have hp := congrArg (fun x : Cols _ => pt x.1) h
    rcases c with i | j <;> rcases c' with i' | j'
    · simp only [colPt] at hp
      exact congrArg Sum.inl (Subtype.ext hp)
    · fin_cases j'
      · exact absurd (show (icol : Tg n) = xcol from ht) (by simp)
      · exact absurd (show (icol : Tg n) = ycol from ht) (by simp)
    · fin_cases j
      · exact absurd (show (xcol : Tg n) = icol from ht) (by simp)
      · exact absurd (show (ycol : Tg n) = icol from ht) (by simp)
    · fin_cases j <;> fin_cases j'
      · rfl
      · exact absurd (show (xcol : Tg n) = ycol from ht) (by simp)
      · exact absurd (show (ycol : Tg n) = xcol from ht) (by simp)
      · rfl
  · rintro ⟨x, hx⟩
    have hc := (mxCol_iff x).mp hx
    have hd := dom_pt x
    cases h : tg x with
    | icol =>
      rw [h] at hd
      exact ⟨.inl ⟨pt x, hd⟩, Subtype.ext ((ext_iff' _ _).mpr ⟨h.symm, rfl⟩)⟩
    | xcol =>
      rw [h] at hd
      exact ⟨.inr 0, Subtype.ext (eq_of_bot (by show (xcol : Tg n) = tg x; rw [h]) h₀ hd)⟩
    | ycol =>
      rw [h] at hd
      exact ⟨.inr 1, Subtype.ext (eq_of_bot (by show (ycol : Tg n) = tg x; rw [h]) h₀ hd)⟩
    | _ => rw [h] at hc; exact absurd hc (by simp [isCol])

end Values

/-- **The count of the output**, on a well-formed instance. -/
theorem sCount_out (a₀ : A) (h₀ : IsBot a₀) (q : Problem.Param) :
    sCount ((interp n spec sel).MapRel A) q =
      aCount q (fun a b : Fin n => a < b) (fun r => sel r = true)
        (valA spec (fun i : Items A => BWWeight i.1) (BWTarget A) (bigH A)) := by
  symm
  refine aCount_congr (Equiv.ofBijective _ (rowPt_bijective a₀ h₀))
    (Equiv.ofBijective _ (colPt_bijective a₀ h₀)) q ?_ ?_ ?_
  · intro a b
    simp only [Equiv.ofBijective_apply]
    change a < b ↔ MXLe (rowPt (spec := spec) (sel := sel) a₀ h₀ a).1
      (rowPt (spec := spec) (sel := sel) a₀ h₀ b).1 ∧ _
    rw [mxLe_iff, ne_eq, ext_iff']
    change a < b ↔ ((a : ℕ) < b ∨ ((row a : Tg n) = row b ∧ True)) ∧
      ¬((row a : Tg n) = row b ∧ a₀ = a₀)
    constructor
    · intro h
      exact ⟨Or.inl h, fun h' => absurd (Tg.row.inj h'.1) (ne_of_lt h)⟩
    · rintro ⟨h | ⟨h, -⟩, h'⟩
      · exact h
      · exact absurd ⟨h, rfl⟩ h'
  · intro a
    simp only [Equiv.ofBijective_apply]
    change _ ↔ MXSel (rowPt (spec := spec) (sel := sel) a₀ h₀ a).1
    rw [mxSel_iff]
    constructor
    · intro h; exact ⟨a, rfl, h⟩
    · rintro ⟨r, hr, hs⟩
      have : a = r := Tg.row.inj hr
      subst this; exact hs
  · intro r c
    simp only [Equiv.ofBijective_apply]
    rw [sVal_out a₀ h₀ _ _ r rfl]
    · rcases c with i | j
      · rfl
      · fin_cases j <;> rfl
    · rcases c with i | j
      · rfl
      · fin_cases j <;> rfl

end Cor11
