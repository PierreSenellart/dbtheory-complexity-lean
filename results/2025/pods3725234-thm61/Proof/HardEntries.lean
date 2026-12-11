import Proof.HardValues

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# The entries of the interpreted structure

Every entry of every point, and `ℓ`, decoded: they are the coordinates of the gadget vectors
of `Proof.HardMath`, with scale `L = 2 ^ (k + 2)`.
-/

namespace CF.Hard

open FirstOrder Language Structure DescriptiveComplexity DescriptiveComplexity.IPRed HT

section Bits

variable {k : ℕ} {A : Type} [Language.binWeights.Structure A] [LinearOrder A]

theorem cfNumBit_iff (o c b : Out k A) : Spec.CFNumBit o c b ↔
    (numF (tg o) (tg c) (tg b)).Realize (fun q : Fin 3 × Fin 1 => el (![o, c, b] q.1)) := by
  show (numF _ _ _).Realize _ ↔ _
  have : (fun p : Fin 3 × Fin 1 => (![o, c, b] p.1).1.2 p.2) =
      fun q : Fin 3 × Fin 1 => el (![o, c, b] q.1) := by
    funext p
    rw [Subsingleton.elim p.2 0]
    rfl
  rw [this]
  rfl

theorem cfEllNum_iff (o : Out k A) : Spec.CFEllNum o ↔
    (ellNumF (tg o)).Realize (fun _ : Fin 1 × Fin 1 => el o) := by
  show (ellNumF _).Realize _ ↔ _
  have : (fun p : Fin 1 × Fin 1 => (![o] p.1).1.2 p.2) = fun _ : Fin 1 × Fin 1 => el o := by
    funext p
    rw [Subsingleton.elim p.2 0, Subsingleton.elim p.1 0]
    rfl
  rw [this]
  rfl

end Bits

namespace Setting

variable {k : ℕ} {A : Type} [Language.binWeights.Structure A] [LinearOrder A]
variable (S : Setting k A)

/-- The items. -/
abbrev Itm (A : Type) [Language.binWeights.Structure A] : Type := {a : A // BWItem a}

/-- A singleton element. -/
def sE (t : HT k) (ht : t ≠ HT.x) (htc : t ≠ HT.itC) (htp : t ≠ HT.prC) (hb0 : t ≠ HT.b0)
    (hb1 : t ≠ HT.b1) : Out k A :=
  sgl t S.a₀ (dom_min ht htc htp hb0 hb1 S.ha₀)

/-- The point `g`. -/
def gE : Out k A := S.sE HT.g (by simp) (by simp) (by simp) (by simp) (by simp)
/-- The point `h`. -/
def hE : Out k A := S.sE HT.h (by simp) (by simp) (by simp) (by simp) (by simp)
/-- The extra point `p j`. -/
def pE (j : Fin (k - 1)) : Out k A := S.sE (HT.p j) (by simp) (by simp) (by simp) (by simp) (by simp)
/-- The query point. -/
def xE : Out k A := sgl HT.x S.a₀ (by simp [domF, S.ha₀, realize_linSent, S.hlin])
/-- The first threshold coordinate. -/
def c0aE : Out k A := S.sE HT.c0a (by simp) (by simp) (by simp) (by simp) (by simp)
/-- The second threshold coordinate. -/
def c0bE : Out k A := S.sE HT.c0b (by simp) (by simp) (by simp) (by simp) (by simp)
/-- The small coordinate. -/
def c1E : Out k A := S.sE HT.c1 (by simp) (by simp) (by simp) (by simp) (by simp)
/-- The item coordinate of `i`. -/
def itCE (i : Itm A) : Out k A := mkE HT.itC i.1 (by simpa [domF] using i.2)
/-- The paired coordinate of `i`. -/
def prCE (i : Itm A) : Out k A := mkE HT.prC i.1 (by simpa [domF] using i.2)

@[simp] theorem tg_gE : tg (S.gE (k := k)) = HT.g := rfl
@[simp] theorem tg_hE : tg (S.hE (k := k)) = HT.h := rfl
@[simp] theorem tg_xE : tg (S.xE (k := k)) = HT.x := rfl
@[simp] theorem tg_pE (j : Fin (k - 1)) : tg (S.pE j) = HT.p j := rfl
@[simp] theorem tg_c0aE : tg (S.c0aE (k := k)) = HT.c0a := rfl
@[simp] theorem tg_c0bE : tg (S.c0bE (k := k)) = HT.c0b := rfl
@[simp] theorem tg_c1E : tg (S.c1E (k := k)) = HT.c1 := rfl
@[simp] theorem tg_itCE (i : Itm A) : tg (itCE (k := k) i) = HT.itC := rfl
@[simp] theorem tg_prCE (i : Itm A) : tg (prCE (k := k) i) = HT.prC := rfl
@[simp] theorem el_itCE (i : Itm A) : el (itCE (k := k) i) = i.1 := rfl
@[simp] theorem el_prCE (i : Itm A) : el (prCE (k := k) i) = i.1 := rfl

/-- The weight of an item. -/
noncomputable def wt (i : Itm A) : ℕ := S.iv (BWBit i.1)
/-- The target. -/
noncomputable def tv : ℕ := S.iv BWTgt
/-- The scale. -/
noncomputable def Lv (k : ℕ) : ℝ := (2 : ℝ) ^ (k + 2)

open Classical in
theorem sum_cP_single (u₀ : ℕ) :
    (∑ u : Fin (k + 2), if (u : ℕ) = u₀ then 2 ^ (u : ℕ) else 0) =
      if u₀ < k + 2 then 2 ^ u₀ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨u₀, h⟩ : Fin (k + 2))]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hb'
      exact hb (Fin.ext hb')
    · simp
  · refine Finset.sum_eq_zero fun u _ => ?_
    rw [if_neg]
    omega

open Classical in
theorem sum_cP_testBit (m : ℕ) (hm : m < 2 ^ (k + 2)) :
    (∑ u : Fin (k + 2), if m.testBit u = true then 2 ^ (u : ℕ) else 0) = m := by
  have := binValue_binEncode (P := Fin (k + 2)) (k := m) (by simpa using hm)
  rw [binValue] at this
  simpa [binEncode] using this

end Setting

end CF.Hard

namespace CF.Hard
namespace Setting
open FirstOrder Language Structure DescriptiveComplexity DescriptiveComplexity.IPRed HT
variable {k : ℕ} {A : Type} [Language.binWeights.Structure A] [LinearOrder A]
variable (S : Setting k A)

/-- The coordinates, indexed by the gadget's coordinate type. -/
def coE : Hard.Co (Itm A) → Out k A
  | .inl i => itCE i
  | .inr (.inl i) => prCE i
  | .inr (.inr c) => ![S.c0aE, S.c0bE, S.c1E] c

theorem isCoord_coE (d : Hard.Co (Itm A)) : isCoord (tg (S.coE d)) = true := by
  rcases d with i | i | c
  · rfl
  · rfl
  · fin_cases c <;> rfl

include S in
open Classical in
theorem den_eq (o c : Out k A) (ho : isPt (tg o) = true) (hc : isCoord (tg c) = true) :
    Spec.natVal (Spec.CFDenBit o c) = 1 := by
  rw [S.natVal_decomp]
  simp only [cfDenBit_iff, ho, hc, true_and, tg_cPE, tg_b0E, tg_b1E, tg_padE, tg_topE,
    HT.cP.injEq, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero]
  simp [Finset.sum_ite_eq']

include S in
open Classical in
theorem entryVal_eq (o c : Out k A) (ho : isPt (tg o) = true) (hc : isCoord (tg c) = true) :
    Spec.entryVal o c =
      (if Spec.CFSgn o c then -1 else 1) * (Spec.natVal (Spec.CFNumBit o c) : ℚ) := by
  rw [Spec.entryVal, Spec.ratVal, S.den_eq o c ho hc]
  simp

open Classical in
theorem num_g (d : Hard.Co (Itm A)) :
    (Spec.natVal (Spec.CFNumBit S.gE (S.coE d)) : ℝ) = gV S.wt S.tv S.P (Lv k) d := by
  rcases d with i | i | c
  · rw [coE, S.natVal_decomp]
    simp [cfNumBit_iff, numF, numG, numH, numP, wt, iv, gV, Lv, Qv]
    ring
  · rw [coE, S.natVal_decomp]
    simp [cfNumBit_iff, numF, numG, numH, numP, gV]
  · fin_cases c
    · simp only [coE, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [S.natVal_decomp]
      simp [cfNumBit_iff, numF, numG, numH, numP, gV, tv, iv, Lv, Mv]
      ring
    · simp only [coE, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [S.natVal_decomp]
      simp [cfNumBit_iff, numF, numG, numH, numP, gV, tv, iv, Lv, Mv]
      ring
    · simp only [coE, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      rw [S.natVal_decomp]
      simp [cfNumBit_iff, numF, numG, numH, numP, gV, Lv]
      have h := sum_cP_single (k := k) (k + 1)
      simp only [lt_add_iff_pos_right, Nat.lt_add_one, ↓reduceIte] at h
      have h' : ((∑ u : Fin (k + 2), if (u : ℕ) = k + 1 then 2 ^ (u : ℕ) else 0 : ℕ) : ℝ) =
          2 ^ (k + 1) := by exact_mod_cast h
      push_cast at h'
      rw [h']
      ring


theorem vec_g (d : Hard.Co (Itm A)) :
    (Spec.entryVal S.gE (S.coE d) : ℝ) = gV S.wt S.tv S.P (Lv k) d := by
  rw [S.entryVal_eq _ _ rfl (S.isCoord_coE d), ← S.num_g d]
  have : ¬ Spec.CFSgn S.gE (S.coE d) := by simp [cfSgn_iff]
  simp [this]

open Classical in
theorem vec_h (d : Hard.Co (Itm A)) :
    (Spec.entryVal S.hE (S.coE d) : ℝ) = hV S.wt S.P (Lv k) d := by
  rw [S.entryVal_eq _ _ rfl (S.isCoord_coE d)]
  rcases d with i | i | c
  · rw [coE, S.natVal_decomp]
    simp [cfSgn_iff, cfNumBit_iff, numF, numG, numH, numP, wt, iv, hV, Lv, Qv, Nat.cast_ite]
    push_cast [apply_ite]
    ring
  · rw [coE, S.natVal_decomp]
    simp [cfSgn_iff, cfNumBit_iff, numF, numG, numH, numP, wt, iv, hV, Lv, Nat.cast_ite]
    push_cast [apply_ite]
    ring
  · fin_cases c
    · simp only [coE, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [S.natVal_decomp]
      simp [cfSgn_iff, cfNumBit_iff, numF, numG, numH, numP, hV, Lv, Mv]
      ring
    · simp only [coE, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [S.natVal_decomp]
      simp [cfSgn_iff, cfNumBit_iff, numF, numG, numH, numP, hV, Lv, Mv]
      ring
    · simp only [coE, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      rw [S.natVal_decomp]
      simp [cfSgn_iff, cfNumBit_iff, numF, numG, numH, numP, hV]

open Classical in
theorem vec_x (d : Hard.Co (Itm A)) : (Spec.entryVal S.xE (S.coE d) : ℝ) = 0 := by
  rw [S.entryVal_eq _ _ rfl (S.isCoord_coE d)]
  rcases d with i | i | c
  · rw [coE, S.natVal_decomp]
    simp [cfNumBit_iff, numF]
  · rw [coE, S.natVal_decomp]
    simp [cfNumBit_iff, numF]
  · fin_cases c <;> simp only [coE, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] <;> rw [S.natVal_decomp] <;> simp [cfNumBit_iff, numF]

open Classical in
theorem vec_p (j : Fin (k - 1)) (d : Hard.Co (Itm A)) :
    (Spec.entryVal (S.pE j) (S.coE d) : ℝ) = pV (j : ℕ) d := by
  rw [S.entryVal_eq _ _ rfl (S.isCoord_coE d)]
  rcases d with i | i | c
  · rw [coE, S.natVal_decomp]
    simp [cfNumBit_iff, numF, numG, numH, numP, pV]
  · rw [coE, S.natVal_decomp]
    simp [cfNumBit_iff, numF, numG, numH, numP, pV]
  · fin_cases c
    · simp only [coE, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [S.natVal_decomp]
      simp [cfNumBit_iff, numF, numG, numH, numP, pV]
    · simp only [coE, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [S.natVal_decomp]
      simp [cfNumBit_iff, numF, numG, numH, numP, pV]
    · simp only [coE, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      rw [S.natVal_decomp]
      simp [cfNumBit_iff, numF, numG, numH, numP, pV, cfSgn_iff, Nat.cast_ite]
      have hj : (j : ℕ) + 1 < 2 ^ (k + 2) := by
        have := j.2
        have : k < 2 ^ (k + 2) := by
          calc k < 2 ^ k := Nat.lt_two_pow_self
            _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have h := sum_cP_testBit (k := k) ((j : ℕ) + 1) hj
      have h' : ((∑ u : Fin (k + 2), if ((j : ℕ) + 1).testBit u = true then 2 ^ (u : ℕ) else 0 : ℕ) : ℝ) =
          (j : ℝ) + 1 := by exact_mod_cast h
      push_cast at h'
      push_cast [apply_ite]
      exact h'

open Classical in
theorem ellVal_eq : (Spec.ellVal (Out k A) : ℝ) = ellV S.tv S.P (Lv k) := by
  rw [Spec.ellVal, Spec.ratVal]
  have hden : Spec.natVal (Spec.CFEllDen (A := Out k A)) = 1 := by
    rw [S.natVal_decomp]
    simp [cfEllDen_iff, Finset.sum_ite_eq']
  have hnum : (Spec.natVal (Spec.CFEllNum (A := Out k A)) : ℝ) =
      2 ^ (k + 2) * S.tv + 2 ^ (k + 2 + S.P) * S.tv + 2 ^ k := by
    rw [S.natVal_decomp]
    simp [cfEllNum_iff, ellNumF, tv, iv]
    have h := sum_cP_single (k := k) k
    simp only [lt_add_iff_pos_right, Nat.ofNat_pos, ↓reduceIte] at h
    have h' : ((∑ u : Fin (k + 2), if (u : ℕ) = k then 2 ^ (u : ℕ) else 0 : ℕ) : ℝ) =
        2 ^ k := by exact_mod_cast h
    push_cast at h'
    rw [h']
    ring
  rw [hden]
  simp only [cfEllSgn_iff, ↓reduceIte, one_mul, Nat.cast_one, div_one, Rat.cast_natCast]
  rw [hnum, ellV, Lv, Qv]
  ring

end Setting
end CF.Hard
