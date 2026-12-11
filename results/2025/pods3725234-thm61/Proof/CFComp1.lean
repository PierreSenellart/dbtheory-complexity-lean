import Proof.CFSound

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Completeness, part 1: the numbers of a certificate

A certificate (`Cert`) is a well-formed structure together with a counterfactual point `z`
whose coordinates are multiples of `1/Δ`, `Δ` a common multiple of all the denominators, and
the two selected farthest points. From it, every number of the system is defined (`Cert.val`).
-/

namespace CF.Cmp

open FirstOrder Language Structure DescriptiveComplexity Spec Sys IPGen Snd Snd.Sol
open Classical

attribute [local instance] ftA

variable {A : Type} [Spec.cfLang.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-- A certificate. -/
structure Cert (k mN : ℕ) (A : Type) [Spec.cfLang.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] where
  W : WF A
  hp : Nat.card {a : A // CFPos a} = (k + 1) / 2
  hn : Nat.card {a : A // CFNeg a} = (k + 1) / 2
  hsg : ¬ CFEllSgn A
  hnum : ∃ b : A, CFEllNum b
  hd : ∀ u v : A, (CFPos u ∨ CFNeg u) → (CFPos v ∨ CFNeg v) → u ≠ v → vecOf u ≠ vecOf v
  ax : A
  ay : A
  hax : CFPos ax ∨ CFNeg ax
  hay : CFPos ay ∨ CFNeg ay
  hside : CFPos ax ↔ CFNeg ay
  z : Coords A → ℝ
  hcost : dist1 (vecOf W.x₀) z ≤ (ellVal A : ℝ)
  hfx : CF.Far (vecOf W.x₀) ax
  hfy : CF.Far z ay
  Δ : ℕ
  hΔ : 0 < Δ
  hD : ∀ p c : A, Pt p → CFCoord c → Spec.natVal (CFDenBit p c) ∣ Δ
  hDℓ : Spec.natVal (CFEllDen (A := A)) ∣ Δ
  hz : ∀ c, ∃ n : ℤ, z c * Δ = n
  hbound : Δ * 2 ^ (NA A + W.P + 4) ≤ 2 ^ (mN * (NA A * NA A) - 2)

namespace Cert

variable {k mN : ℕ} (C : Cert k mN A)

/-- The denominator of an entry. -/
noncomputable def D (p c : A) : ℕ := Spec.natVal (Db p c)
/-- The numerator of an entry. -/
noncomputable def N (p c : A) : ℕ := Spec.natVal (Nb p c)
/-- The scale of an entry. -/
noncomputable def G (p c : A) : ℕ := C.Δ / D p c
/-- The rank of a bit position. -/
noncomputable def rk (q : A) : ℕ := bitRank CFLe CFBitpos q

/-- The scaled coordinates of `z`. -/
noncomputable def Zc (c : A) : ℤ := if h : CFCoord c then (C.hz ⟨c, h⟩).choose else 0

/-- The scaled entries. -/
noncomputable def Eval (p c : A) : ℕ := if En p c then N p c * C.G p c else 0

/-- The signed scaled entries. -/
noncomputable def Ev (p c : A) : ℤ := if CFSgn p c then -(C.Eval p c : ℤ) else (C.Eval p c : ℤ)

/-- The scaled coordinate of a slot. -/
noncomputable def Zv (z c : A) : ℤ := if Pt z then C.Ev z c else C.Zc c

/-- The difference of a slot index `(z, u, c)`. -/
noncomputable def dif (idx : Fin 3 → A) : ℤ := C.Zv (idx 0) (idx 2) - C.Ev (idx 1) (idx 2)

/-- The part of `PP`. -/
noncomputable def PPv (idx : Fin 3 → A) : ℕ := (C.dif idx).toNat
/-- The part of `QQ`. -/
noncomputable def QQv (idx : Fin 3 → A) : ℕ := (-C.dif idx).toNat

/-- The totals. -/
noncomputable def TOTv (idx : Fin 3 → A) : ℕ :=
  ∑ c, if CFCoord c then
    (if idx 0 = idx 1 then C.PPv (tr c (idx 1) c) + C.QQv (tr c (idx 1) c)
      else C.PPv (tr (idx 0) (idx 1) c) + C.QQv (tr (idx 0) (idx 1) c)) else 0

/-- The selectors. -/
def Zb (idx : Fin 3 → A) : Prop := (idx 1 = C.W.x₀ ∧ idx 0 = C.ax) ∨ (idx 1 = idx 0 ∧ idx 0 = C.ay)

/-- The total of the slot of `w` (the query, or `y`) for the point `a`. -/
noncomputable def slotTOT (a w : A) : ℕ :=
  if CFQuery w then C.TOTv (tr w a (m0 A)) else C.TOTv (tr a a (m0 A))

/-- The place value `M`. -/
noncomputable abbrev Mc (k mN : ℕ) (hmN : 2 ≤ mN) (A : Type) [Spec.cfLang.Structure A]
    [LinearOrder A] [Finite A] [Nonempty A] : ℕ := Mv (sys (wfcF k) mN hmN) A

variable (hmN : 2 ≤ mN)

/-- **The numbers.** -/
noncomputable def val : NF → (Fin 3 → A) → ℕ
  | .DEL => fun _ => C.Δ
  | .V | .V2 => fun idx => if En (idx 0) (idx 1) ∧ CFBitpos (idx 2) then
      2 ^ rk (idx 2) * C.G (idx 0) (idx 1) else 0
  | .E => fun idx => C.Eval (idx 0) (idx 1)
  | .YP => fun idx => (C.Zc (idx 0)).toNat
  | .YM => fun idx => (-C.Zc (idx 0)).toNat
  | .PP => C.PPv
  | .QQ => C.QQv
  | .H => fun idx =>
      (if (CFPos (idx 0) ∨ CFNeg (idx 0) ∨ CFQuery (idx 0)) ∧ CFSgn (idx 0) (idx 2)
        then C.Eval (idx 0) (idx 2) else 0) +
      (if ¬ CFSgn (idx 1) (idx 2) then C.Eval (idx 1) (idx 2) else 0) +
      (if idx 0 = idx 2 then (-C.Zc (idx 2)).toNat else 0) + C.PPv idx
  | .SP => fun idx => if 0 ≤ C.dif idx then Mc k mN hmN A - C.PPv idx else 0
  | .SQ => fun idx => if 0 ≤ C.dif idx then 0 else Mc k mN hmN A - C.QQv idx
  | .TOT => C.TOTv
  | .CS => fun _ => C.Eval C.W.x₀ C.W.x₀ - C.TOTv (tr C.W.x₀ C.W.x₀ (m0 A))
  | .DSS => fun idx => C.TOTv (tr (idx 0) (idx 1) (m0 A)) - 1
  | .H2 => fun idx => C.slotTOT (idx 0) (idx 2) +
      (if C.Zb (tr (idx 0) (idx 2) (m0 A)) then 0 else Mc k mN hmN A)
  | .SC => fun idx => (C.slotTOT (idx 0) (idx 2) +
      (if C.Zb (tr (idx 0) (idx 2) (m0 A)) then 0 else Mc k mN hmN A)) -
      C.slotTOT (idx 1) (idx 2) - (if CFPos (idx 0) then 1 else 0)

/-- **The bits.** -/
def bt : BF → (Fin 3 → A) → Prop
  | .s => fun idx => 0 ≤ C.dif idx
  | .Z => C.Zb

/-! ### Identities -/

theorem hq : CFQuery C.W.x₀ := (C.W.hx₀ _).mpr rfl

theorem en_cases {p c : A} (h : En p c) :
    (Pt p ∧ CFCoord c) ∨ (p = C.W.x₀ ∧ c = C.W.x₀) := by
  rcases h with ⟨hp, hc⟩ | ⟨hq, hc⟩
  · exact Or.inl ⟨hp, hc⟩
  · have := (C.W.hx₀ p).mp hq
    exact Or.inr ⟨this, hc.trans this⟩

include C in
theorem D_pos {p c : A} (h : En p c) : 0 < D p c := by
  rcases C.en_cases h with ⟨hp, hc⟩ | ⟨rfl, rfl⟩
  · exact natD_pos C.W hp hc
  · exact natD_ell_pos C.W

theorem D_dvd {p c : A} (h : En p c) : D p c ∣ C.Δ := by
  rcases C.en_cases h with ⟨hp, hc⟩ | ⟨rfl, rfl⟩
  · rw [D, Db_pt C.W hp hc]; exact C.hD p c hp hc
  · rw [D, Db_ell C.W]; exact C.hDℓ

theorem D_mul_G {p c : A} (h : En p c) : D p c * C.G p c = C.Δ :=
  Nat.mul_div_cancel' (C.D_dvd h)

theorem rk_eq (i : Fin C.W.P) : rk (C.W.eq i) = i := C.W.hen.bitRank_eq i

theorem natVal_lt (b : A → Prop) : Spec.natVal b < 2 ^ C.W.P := by
  rw [C.W.natVal_eq]
  have h1 : (∑ i : Fin C.W.P, if b (C.W.eq i) then 2 ^ (i : ℕ) else 0) ≤
      ∑ i : Fin C.W.P, 2 ^ (i : ℕ) := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
  have h2 : ∑ i : Fin C.W.P, 2 ^ (i : ℕ) = 2 ^ C.W.P - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) C.W.P, Nat.geomSum_eq (le_refl 2) C.W.P]
    simp
  have h3 : 1 ≤ 2 ^ C.W.P := Nat.one_le_two_pow
  omega

theorem sum_Db {p c : A} (h : En p c) :
    (∑ q, if (CFCoord c ∧ CFDenBit p c q) ∨ (CFQuery p ∧ c = p ∧ CFEllDen q) then
      C.val hmN .V (tr p c q) else 0) = C.Δ := by
  rw [← C.D_mul_G h, sum_bitpos C.W]
  · rw [D, C.W.natVal_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [val, tr_0, tr_1, tr_2, C.rk_eq]
    by_cases hd : Db p c (C.W.eq i)
    · have hd' : (CFCoord c ∧ CFDenBit p c (C.W.eq i)) ∨
          (CFQuery p ∧ c = p ∧ CFEllDen (C.W.eq i)) := hd
      rw [if_pos hd', if_pos ⟨h, (C.W.hen.posn_iff _).mpr ⟨i, rfl⟩⟩, if_pos hd]
    · have hd' : ¬ ((CFCoord c ∧ CFDenBit p c (C.W.eq i)) ∨
          (CFQuery p ∧ c = p ∧ CFEllDen (C.W.eq i))) := hd
      rw [if_neg hd', if_neg hd, zero_mul]
  · intro q hq
    rw [if_neg]
    rintro (⟨-, h'⟩ | ⟨-, -, h'⟩)
    · exact hq (C.W.bitpos_of_denBit h')
    · exact hq (C.W.bitpos_of_ellDen h')

theorem sum_Nb {p c : A} (h : En p c) :
    (∑ q, if (CFCoord c ∧ CFNumBit p c q) ∨ (CFQuery p ∧ c = p ∧ CFEllNum q) then
      C.val hmN .V (tr p c q) else 0) = C.Eval p c := by
  rw [Eval, if_pos h, sum_bitpos C.W]
  · rw [N, C.W.natVal_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [val, tr_0, tr_1, tr_2, C.rk_eq]
    by_cases hd : Nb p c (C.W.eq i)
    · have hd' : (CFCoord c ∧ CFNumBit p c (C.W.eq i)) ∨
          (CFQuery p ∧ c = p ∧ CFEllNum (C.W.eq i)) := hd
      rw [if_pos hd', if_pos ⟨h, (C.W.hen.posn_iff _).mpr ⟨i, rfl⟩⟩, if_pos hd]
    · have hd' : ¬ ((CFCoord c ∧ CFNumBit p c (C.W.eq i)) ∨
          (CFQuery p ∧ c = p ∧ CFEllNum (C.W.eq i))) := hd
      rw [if_neg hd', if_neg hd, zero_mul]
  · intro q hq
    rw [if_neg]
    rintro (⟨-, h'⟩ | ⟨-, -, h'⟩)
    · exact hq (C.W.bitpos_of_numBit h')
    · exact hq (C.W.bitpos_of_ellNum h')

theorem Ev_eq {p c : A} (hp : Pt p) (hc : CFCoord c) :
    (C.Ev p c : ℝ) = C.Δ * (Spec.entryVal p c : ℝ) := by
  have he : En p c := Or.inl ⟨hp, hc⟩
  have h1 := C.D_mul_G he
  have hD := C.D_pos he
  rw [D, Db_pt C.W hp hc] at h1 hD
  rw [Ev, Eval, if_pos he, N, Nb_pt C.W hp hc, Spec.entryVal, Spec.ratVal]
  have hD' : (Spec.natVal (CFDenBit p c) : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have e1 : (C.Δ : ℝ) = Spec.natVal (CFDenBit p c) * C.G p c := by rw [← h1]; push_cast; ring
  split_ifs with hs
  · push_cast; rw [e1]; field_simp
  · push_cast; rw [e1]; field_simp

theorem Eval_ell : (C.Eval C.W.x₀ C.W.x₀ : ℝ) = C.Δ * (Spec.ellVal A : ℝ) := by
  have he : En C.W.x₀ C.W.x₀ := Or.inr ⟨C.hq, rfl⟩
  have h1 := C.D_mul_G he
  have hD := C.D_pos he
  rw [D, Db_ell C.W] at h1 hD
  rw [Eval, if_pos he, N, Nb_ell C.W, Spec.ellVal, Spec.ratVal, if_neg C.hsg]
  have hD' : (Spec.natVal (CFEllDen (A := A)) : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have e1 : (C.Δ : ℝ) = Spec.natVal (CFEllDen (A := A)) * C.G C.W.x₀ C.W.x₀ := by
    rw [← h1]; push_cast; ring
  push_cast; rw [e1]; field_simp

theorem Zc_eq {c : A} (hc : CFCoord c) : (C.Zc c : ℝ) = C.Δ * C.z ⟨c, hc⟩ := by
  rw [Zc, dif_pos hc, ← (C.hz ⟨c, hc⟩).choose_spec]
  ring

theorem PP_add_QQ (idx : Fin 3 → A) : ((C.PPv idx : ℕ) : ℤ) + C.QQv idx = |C.dif idx| := by
  simp only [PPv, QQv]
  rcases le_or_gt 0 (C.dif idx) with h | h
  · rw [Int.toNat_of_nonneg h, abs_of_nonneg h]
    have : (-C.dif idx).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    rw [this]; simp
  · rw [abs_of_neg h, Int.toNat_of_nonneg (by omega : 0 ≤ -C.dif idx)]
    have : (C.dif idx).toNat = 0 := Int.toNat_eq_zero.mpr h.le
    rw [this]; simp

theorem PP_sub_QQ (idx : Fin 3 → A) : ((C.PPv idx : ℕ) : ℤ) - C.QQv idx = C.dif idx := by
  simp only [PPv, QQv]
  exact Int.toNat_sub_toNat_neg _

theorem TOT_pt {z u : A} (hz : Pt z) (hu : Pt u) (hne : z ≠ u) :
    (C.TOTv (tr z u (m0 A)) : ℝ) = C.Δ * dist1 (vecOf z) (vecOf u) := by
  have hv : ∀ w, Pt w → vecOf w = fun c : Coords A =>
      (fun a : A => if CFCoord a then (Spec.entryVal w a : ℝ) else 0) c.1 := by
    intro w hw; funext c; simp [vecOf, c.2]
  rw [hv z hz, hv u hu,
    dist1_coords (fun a => if CFCoord a then (Spec.entryVal z a : ℝ) else 0)
      (fun a => if CFCoord a then (Spec.entryVal u a : ℝ) else 0), Finset.mul_sum, TOTv]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : CFCoord c
  · simp only [hc, if_true, tr_0, tr_1, hne, if_false]
    have := C.PP_add_QQ (tr z u c)
    have h2 : ((C.PPv (tr z u c) : ℕ) : ℝ) + (C.QQv (tr z u c) : ℝ) = |(C.dif (tr z u c) : ℝ)| := by
      exact_mod_cast this
    rw [h2]
    simp only [dif, Zv, tr_0, tr_1, tr_2, hz, if_true]
    push_cast
    rw [C.Ev_eq hz hc, C.Ev_eq hu hc, ← mul_sub, abs_mul,
      abs_of_pos (by exact_mod_cast C.hΔ : (0 : ℝ) < C.Δ)]
  · simp [hc]

theorem TOT_y {u : A} (hu : Pt u) :
    (C.TOTv (tr u u (m0 A)) : ℝ) = C.Δ * dist1 C.z (vecOf u) := by
  have hv : vecOf u = fun c : Coords A =>
      (fun a : A => if CFCoord a then (Spec.entryVal u a : ℝ) else 0) c.1 := by
    funext c; simp [vecOf, c.2]
  have hz : C.z = fun c : Coords A =>
      (fun a : A => if h : CFCoord a then C.z ⟨a, h⟩ else 0) c.1 := by
    funext c; simp [c.2]
  rw [hv, hz,
    dist1_coords (fun a => if h : CFCoord a then C.z ⟨a, h⟩ else 0)
      (fun a => if CFCoord a then (Spec.entryVal u a : ℝ) else 0), Finset.mul_sum, TOTv]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : CFCoord c
  · simp only [hc, if_true, dif_pos hc, tr_0, tr_1, if_pos rfl]
    have := C.PP_add_QQ (tr c u c)
    have h2 : ((C.PPv (tr c u c) : ℕ) : ℝ) + (C.QQv (tr c u c) : ℝ) = |(C.dif (tr c u c) : ℝ)| := by
      exact_mod_cast this
    have hcp : ¬ Pt c := fun h => C.W.pt_not_coord h hc
    rw [h2]
    simp only [dif, Zv, tr_0, tr_1, tr_2, hcp, if_false]
    push_cast
    rw [C.Zc_eq hc, C.Ev_eq hu hc, ← mul_sub, abs_mul,
      abs_of_pos (by exact_mod_cast C.hΔ : (0 : ℝ) < C.Δ)]
  · simp [hc]

/-! ### Bounds -/

/-- The bound on the genuine numbers. -/
noncomputable def Bd : ℕ := C.Δ * 2 ^ (NA A + C.W.P + 3)

theorem G_le (p c : A) : C.G p c ≤ C.Δ := Nat.div_le_self _ _

theorem Eval_le (p c : A) : C.Eval p c ≤ 2 ^ C.W.P * C.Δ := by
  unfold Eval
  split_ifs
  · exact Nat.mul_le_mul (C.natVal_lt _).le (C.G_le p c)
  · exact Nat.zero_le _

theorem Ev_abs_le (p c : A) : |C.Ev p c| ≤ 2 ^ C.W.P * C.Δ := by
  have := C.Eval_le p c
  unfold Ev
  split_ifs <;> simp only [abs_neg, Nat.abs_cast] <;> exact_mod_cast this

theorem ratVal_abs_le (sg : Prop) (num den : A → Prop) (hd : 0 < Spec.natVal den) :
    |(Spec.ratVal sg num den : ℝ)| ≤ 2 ^ C.W.P := by
  have hn := C.natVal_lt num
  have hd' : (1 : ℝ) ≤ Spec.natVal den := by exact_mod_cast hd
  have hn' : (Spec.natVal num : ℝ) ≤ 2 ^ C.W.P := by exact_mod_cast hn.le
  have habs : |(Spec.ratVal sg num den : ℝ)| = (Spec.natVal num : ℝ) / Spec.natVal den := by
    rw [Spec.ratVal]
    by_cases hs : sg
    · simp only [hs, if_true]
      push_cast
      rw [neg_one_mul, neg_div, abs_neg, abs_of_nonneg (by positivity)]
    · simp only [hs, if_false]
      push_cast
      rw [one_mul, abs_of_nonneg (by positivity)]
  rw [habs]
  calc (Spec.natVal num : ℝ) / Spec.natVal den ≤ Spec.natVal num / 1 :=
        div_le_div_of_nonneg_left (by positivity) one_pos hd'
    _ ≤ 2 ^ C.W.P := by rw [div_one]; exact hn'

theorem z_abs_le (c : Coords A) : |C.z c| ≤ 2 ^ (C.W.P + 1) := by
  have h1 : |C.z c - (vecOf C.W.x₀ c)| ≤ dist1 (vecOf C.W.x₀) C.z := by
    rw [dist1, finsum_eq_sum_of_fintype, abs_sub_comm]
    exact Finset.single_le_sum (f := fun i => |vecOf C.W.x₀ i - C.z i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ c)
  have hxpt : Pt C.W.x₀ := Or.inr (Or.inr C.hq)
  have h2 : |vecOf C.W.x₀ c| ≤ 2 ^ C.W.P := by
    have hD := natD_pos C.W hxpt c.2
    rw [Db_pt C.W hxpt c.2] at hD
    exact C.ratVal_abs_le _ _ _ hD
  have h3 : (Spec.ellVal A : ℝ) ≤ 2 ^ C.W.P := by
    have hD := natD_ell_pos C.W
    rw [Db_ell C.W] at hD
    exact (le_abs_self _).trans (C.ratVal_abs_le _ _ _ hD)
  have := abs_sub_abs_le_abs_sub (C.z c) (vecOf C.W.x₀ c)
  have := C.hcost
  rw [pow_succ]
  linarith

theorem Zc_abs_le (c : A) : |C.Zc c| ≤ 2 ^ (C.W.P + 1) * C.Δ := by
  by_cases hc : CFCoord c
  · have h := C.Zc_eq hc
    have hz := C.z_abs_le ⟨c, hc⟩
    have : |(C.Zc c : ℝ)| ≤ 2 ^ (C.W.P + 1) * C.Δ := by
      rw [h, abs_mul, abs_of_pos (by exact_mod_cast C.hΔ : (0 : ℝ) < C.Δ), mul_comm]
      exact mul_le_mul_of_nonneg_right hz (by positivity)
    exact_mod_cast this
  · simp [Zc, hc]

theorem dif_abs_le (idx : Fin 3 → A) : |C.dif idx| ≤ 2 ^ (C.W.P + 2) * C.Δ := by
  have h1 : |C.Zv (idx 0) (idx 2)| ≤ 2 ^ (C.W.P + 1) * C.Δ := by
    unfold Zv
    split_ifs
    · refine (C.Ev_abs_le _ _).trans ?_
      have : (2 : ℤ) ^ C.W.P ≤ 2 ^ (C.W.P + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact_mod_cast Nat.mul_le_mul_right _ (by exact_mod_cast this)
    · exact C.Zc_abs_le _
  have h2 := C.Ev_abs_le (idx 1) (idx 2)
  unfold dif
  have := abs_sub (C.Zv (idx 0) (idx 2)) (C.Ev (idx 1) (idx 2))
  push_cast at h1 h2 ⊢
  have e1 : (2 : ℤ) ^ (C.W.P + 2) * C.Δ = 2 * (2 ^ (C.W.P + 1) * C.Δ) := by ring
  have e2 : (2 : ℤ) ^ (C.W.P + 1) * C.Δ = 2 * (2 ^ C.W.P * C.Δ) := by ring
  have : (0 : ℤ) ≤ 2 ^ C.W.P * C.Δ := by positivity
  linarith

theorem PP_le (idx : Fin 3 → A) : C.PPv idx ≤ 2 ^ (C.W.P + 2) * C.Δ := by
  have h := C.dif_abs_le idx
  have h1 := C.PP_add_QQ idx
  have : ((C.PPv idx : ℕ) : ℤ) ≤ 2 ^ (C.W.P + 2) * C.Δ := by
    have := Nat.cast_nonneg (α := ℤ) (C.QQv idx)
    push_cast at h ⊢; linarith
  exact_mod_cast this

theorem QQ_le (idx : Fin 3 → A) : C.QQv idx ≤ 2 ^ (C.W.P + 2) * C.Δ := by
  have h := C.dif_abs_le idx
  have h1 := C.PP_add_QQ idx
  have : ((C.QQv idx : ℕ) : ℤ) ≤ 2 ^ (C.W.P + 2) * C.Δ := by
    have := Nat.cast_nonneg (α := ℤ) (C.PPv idx)
    push_cast at h ⊢; linarith
  exact_mod_cast this

theorem TOT_le (idx : Fin 3 → A) : C.TOTv idx ≤ C.Bd := by
  unfold TOTv Bd
  have hterm : ∀ c, (if CFCoord c then
      (if idx 0 = idx 1 then C.PPv (tr c (idx 1) c) + C.QQv (tr c (idx 1) c)
        else C.PPv (tr (idx 0) (idx 1) c) + C.QQv (tr (idx 0) (idx 1) c)) else 0) ≤
      2 ^ (C.W.P + 3) * C.Δ := by
    intro c
    have e : 2 ^ (C.W.P + 3) * C.Δ = 2 ^ (C.W.P + 2) * C.Δ + 2 ^ (C.W.P + 2) * C.Δ := by ring
    split_ifs
    · have := C.PP_le (tr c (idx 1) c); have := C.QQ_le (tr c (idx 1) c); omega
    · have := C.PP_le (tr (idx 0) (idx 1) c); have := C.QQ_le (tr (idx 0) (idx 1) c); omega
    · exact Nat.zero_le _
  calc (∑ c, _) ≤ ∑ _c : A, 2 ^ (C.W.P + 3) * C.Δ := Finset.sum_le_sum fun c _ => hterm c
    _ = NA A * (2 ^ (C.W.P + 3) * C.Δ) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, NA, Nat.card_eq_fintype_card]
    _ ≤ 2 ^ NA A * (2 ^ (C.W.P + 3) * C.Δ) :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
    _ = C.Δ * 2 ^ (NA A + C.W.P + 3) := by ring

theorem Bd_le : 4 * C.Bd ≤ Mc k mN hmN A := by
  have h := C.hbound
  unfold Bd Mc Mv
  simp only [IPGen.W]
  have hW : 4 ≤ mN * (NA A * NA A) - 2 := by
    by_contra hc
    have : 2 ^ (mN * (NA A * NA A) - 2) < 2 ^ 4 :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have : 2 ^ 4 ≤ C.Δ * 2 ^ (NA A + C.W.P + 4) := by
      calc 2 ^ 4 ≤ 2 ^ (NA A + C.W.P + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ C.Δ * 2 ^ (NA A + C.W.P + 4) := Nat.le_mul_of_pos_left _ C.hΔ
    omega
  have e1 : 2 ^ (mN * (NA A * NA A) - 1) = 2 * 2 ^ (mN * (NA A * NA A) - 2) := by
    rw [← pow_succ']; congr 1; omega
  have e2 : C.Δ * 2 ^ (NA A + C.W.P + 4) = 2 * (C.Δ * 2 ^ (NA A + C.W.P + 3)) := by ring
  omega

include C in
theorem M_lt : 2 * Mc k mN hmN A = 2 ^ IPGen.W (sys (wfcF k) mN hmN) A := by
  have := C.Bd_le hmN
  unfold Mc Mv at *
  have hpos : 1 ≤ IPGen.W (sys (wfcF k) mN hmN) A := by
    by_contra hc
    have h0 : IPGen.W (sys (wfcF k) mN hmN) A = 0 := by omega
    have h1 : 1 ≤ C.Bd := by unfold Bd; exact Nat.mul_pos C.hΔ (by positivity)
    rw [h0] at this
    norm_num at this
    omega
  rw [← pow_succ']
  congr 1
  omega

end Cert

end CF.Cmp
