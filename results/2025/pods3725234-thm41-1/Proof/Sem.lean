import Proof.Interp

/-!
# The interpreted structure: points, numbers and real vectors
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {H B : ℕ} {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

theorem dom_single (t : MTag H B) (ht : t.isSingle = true) (w : Fin 2 → A) :
    Dom t w ↔ w 0 = w 1 ∧ ∀ a, w 0 ≤ a := by
  cases t <;> simp_all [Dom, MTag.isSingle]

omit [Language.markedGraph.Structure A] [LinearOrder A] in
theorem fin2_eq (w : Fin 2 → A) : w = ![w 0, w 1] := by
  funext j; fin_cases j <;> rfl

theorem tg_inj {x y : M H B A} (ht : tg x = tg y) (hc : co x = co y) : x = y :=
  Subtype.ext (Prod.ext ht hc)

section Points

variable (m : A) (hm : ∀ a, m ≤ a)

/-- The element `(t, (m, m))` of a single-element tag. -/
def spt (t : MTag H B) (ht : t.isSingle = true) : M H B A :=
  ⟨(t, ![m, m]), (realize_dom t _).mpr ((dom_single t ht _).mpr ⟨rfl, hm⟩)⟩

include hm in
theorem eq_spt (x : M H B A) (ht : (tg x).isSingle = true) : x = spt m hm (tg x) ht := by
  obtain ⟨⟨t, w⟩, hw⟩ := x
  have hd := (dom_single t ht w).mp ((realize_dom t w).mp hw)
  have h0 : w 0 = m := le_antisymm (hd.2 m) (hm _)
  apply tg_inj
  · rfl
  · simp only [spt, co]
    rw [fin2_eq w, ← hd.1, h0]

end Points

/-- The dimension of the vertex `a`. -/
def dV (a : A) : M H B A := ⟨(.dimV, ![a, a]), (realize_dom _ _).mpr rfl⟩

theorem eq_dV (x : M H B A) (ht : tg x = .dimV) : x = dV (co x 0) := by
  obtain ⟨⟨t, w⟩, hw⟩ := x
  simp only [tg] at ht
  subst ht
  have hd : w 0 = w 1 := (realize_dom _ w).mp hw
  apply tg_inj
  · rfl
  · simp only [dV, co]
    conv_lhs => rw [fin2_eq w, ← hd]

theorem dV_injective : Function.Injective (dV : A → M H B A) := by
  intro a b h
  have := congrArg (fun x : M H B A => co x 0) h
  simpa [dV, co] using this

/-! ### Bit positions -/

section Bits

variable (m : A) (hm : ∀ a, m ≤ a)

/-- The bit position of index `i`. -/
def posnPt (i : Fin B) : M H B A := spt m hm (.posn i) rfl

theorem binEnum : BinEnum (Spec.MSLe (A := M H B A)) Spec.MSPosn (posnPt (H := H) m hm) where
  injective i j h := by
    have := congrArg tg h
    simpa [posnPt, spt, tg] using this
  posn_iff q := by
    rw [posn_iff]
    constructor
    · intro h
      obtain ⟨⟨t, w⟩, hw⟩ := q
      cases t <;> simp [MTag.isPosn] at h
      rename_i i
      exact ⟨i, eq_spt m hm _ rfl⟩
    · rintro ⟨i, rfl⟩; rfl
  le_iff i j := by
    rw [le_iff]
    simp [posnPt, spt, tg]

end Bits

/-! ### Coordinates -/

open Classical in
/-- The numerator of the coordinate of `v` in dimension `d`. -/
noncomputable def numNat (v d : M H B A) : ℕ :=
  if SmallP (tg v) (tg d) (co v 0) (co v 1) (co d 0) then 1
  else if BigP (tg v) (tg d) (co v 0) (co v 1) (co d 0) then (tg v).lvl + 4 else 0

theorem lvl_le (t : MTag H B) : t.lvl ≤ H := by
  cases t <;> simp only [MTag.lvl] <;> omega

section Coord

variable (m : A) (hm : ∀ a, m ≤ a) (hB : H + 4 < 2 ^ B)

include hm hB in
theorem numVal_eq (v d : M H B A) : Spec.numVal v d = numNat v d := by
  have hl := lvl_le (tg v)
  unfold Spec.numVal
  apply (binEnum m hm).binNum_eq_of_testBit
  · unfold numNat
    split_ifs
    · have : 1 ≤ 2 ^ B := Nat.one_le_two_pow; omega
    · omega
    · exact Nat.two_pow_pos B
  · intro i
    rw [num_iff]
    simp only [posnPt, spt, tg, MTag.posn.injEq, exists_eq_left']
    unfold numNat
    split_ifs with h1 h2 <;> simp_all

include hm hB in
theorem denVal_eq (v d : M H B A) (hv : (tg v).isVec = true) (hd : (tg d).isDim = true) :
    Spec.denVal v d = (tg v).lvl + 3 := by
  have hl := lvl_le (tg v)
  unfold Spec.denVal
  apply (binEnum m hm).binNum_eq_of_testBit
  · omega
  · intro i
    rw [den_iff]
    simp [posnPt, spt, tg, hv, hd]

include hm hB in
open Classical in
theorem coordVal_eq (v d : M H B A) (hv : (tg v).isVec = true) (hd : (tg d).isDim = true) :
    Spec.coordVal v d =
      if SmallP (tg v) (tg d) (co v 0) (co v 1) (co d 0) then eps (tg v).lvl
      else if BigP (tg v) (tg d) (co v 0) (co v 1) (co d 0) then 1 + eps (tg v).lvl else 0 := by
  unfold Spec.coordVal
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_minus v d)), numVal_eq m hm hB, denVal_eq m hm hB v d hv hd]
  have hpos : (0 : ℝ) < ((tg v).lvl : ℝ) + 3 := by positivity
  unfold numNat eps
  split_ifs
  · push_cast; ring
  · push_cast; field_simp; ring
  · simp

end Coord

/-! ### Dimensions -/

section Dims

variable (m : A) (hm : ∀ a, m ≤ a)

/-- The dimension of the vertex `a`. -/
def DV (a : A) : Spec.Dims (M H B A) := ⟨dV a, (dim_iff _).mpr rfl⟩

/-- The first extra dimension. -/
def DX : Spec.Dims (M H B A) := ⟨spt m hm .dimX rfl, (dim_iff _).mpr rfl⟩

/-- The second extra dimension. -/
def DY : Spec.Dims (M H B A) := ⟨spt m hm .dimY rfl, (dim_iff _).mpr rfl⟩

theorem dims_cases (d : Spec.Dims (M H B A)) : (∃ a, d = DV a) ∨ d = DX m hm ∨ d = DY m hm := by
  obtain ⟨x, hx⟩ := d
  rw [dim_iff] at hx
  rcases x with ⟨⟨t, w⟩, hw⟩
  cases t <;> simp [MTag.isDim] at hx
  · exact Or.inl ⟨w 0, Subtype.ext (eq_dV _ rfl)⟩
  · exact Or.inr (Or.inl (Subtype.ext (eq_spt m hm _ rfl)))
  · exact Or.inr (Or.inr (Subtype.ext (eq_spt m hm _ rfl)))

@[simp] theorem DV_inj {a b : A} : (DV a : Spec.Dims (M H B A)) = DV b ↔ a = b :=
  ⟨fun h => dV_injective (congrArg Subtype.val h), fun h => h ▸ rfl⟩

@[simp] theorem DV_ne_DX (a : A) : (DV a : Spec.Dims (M H B A)) ≠ DX m hm := fun h => by
  have := congrArg (fun d : Spec.Dims (M H B A) => tg d.1) h
  simp [DV, DX, dV, spt, tg] at this

@[simp] theorem DV_ne_DY (a : A) : (DV a : Spec.Dims (M H B A)) ≠ DY m hm := fun h => by
  have := congrArg (fun d : Spec.Dims (M H B A) => tg d.1) h
  simp [DV, DY, dV, spt, tg] at this

@[simp] theorem DX_ne_DY : (DX m hm : Spec.Dims (M H B A)) ≠ DY m hm := fun h => by
  have := congrArg (fun d : Spec.Dims (M H B A) => tg d.1) h
  simp [DX, DY, spt, tg] at this

@[simp] theorem tg_DV (a : A) : tg (DV a : Spec.Dims (M H B A)).1 = .dimV := rfl
@[simp] theorem co_DV (a : A) : co (DV a : Spec.Dims (M H B A)).1 0 = a := rfl
@[simp] theorem tg_DX : tg (DX m hm : Spec.Dims (M H B A)).1 = .dimX := rfl
@[simp] theorem tg_DY : tg (DY m hm : Spec.Dims (M H B A)).1 = .dimY := rfl

@[simp] theorem DX_ne_DV (a : A) : DX m hm ≠ (DV a : Spec.Dims (M H B A)) := (DV_ne_DX m hm a).symm
@[simp] theorem DY_ne_DV (a : A) : DY m hm ≠ (DV a : Spec.Dims (M H B A)) := (DV_ne_DY m hm a).symm
@[simp] theorem DY_ne_DX : DY m hm ≠ (DX m hm : Spec.Dims (M H B A)) := (DX_ne_DY m hm).symm

end Dims

/-! ### The vectors -/

section Vecs

open Classical

variable (m : A) (hm : ∀ a, m ≤ a) (hB : H + 4 < 2 ^ B)

/-- The negative example of the edge `(a, b)` at level `h`. -/
def negPt (h : Fin H) (a b : A) (he : Edge a b) : M H B A :=
  ⟨(.neg h, ![a, b]), (realize_dom _ _).mpr he⟩

/-- The positive guard of `(a, b)` at level `h`. -/
def posPt (h : Fin H) (a b : A) (he : Edge a b) : M H B A :=
  ⟨(.pos h, ![a, b]), (realize_dom _ _).mpr he⟩

include hm hB in
theorem vecVal_negPt (h : Fin H) (a b : A) (he : Edge a b) :
    Spec.vecVal (negPt (B := B) h a b he) = negVec h (DV a) (DV b) := by
  funext d
  rw [Spec.vecVal, coordVal_eq m hm hB _ _ rfl ((dim_iff _).mp d.2)]
  rcases dims_cases m hm d with ⟨c, rfl⟩ | rfl | rfl <;>
    simp [negVec, SmallP, BigP, negPt, MTag.lvl, co]

include hm hB in
theorem vecVal_posPt (h : Fin H) (a b : A) (he : Edge a b) :
    Spec.vecVal (posPt (B := B) h a b he) = posVec h (DV a) (DV b) := by
  funext d
  rw [Spec.vecVal, coordVal_eq m hm hB _ _ rfl ((dim_iff _).mp d.2)]
  rcases dims_cases m hm d with ⟨c, rfl⟩ | rfl | rfl <;>
    simp [posVec, SmallP, BigP, posPt, MTag.lvl, co]

include hB in
theorem vecVal_negX (h : Fin H) :
    Spec.vecVal (spt (B := B) m hm (.negX h) rfl) = negVec h (DX m hm) (DY m hm) := by
  funext d
  rw [Spec.vecVal, coordVal_eq m hm hB _ _ rfl ((dim_iff _).mp d.2)]
  rcases dims_cases m hm d with ⟨c, rfl⟩ | rfl | rfl <;>
    simp [negVec, SmallP, BigP, spt, MTag.lvl]

include hB in
theorem vecVal_posX (h : Fin H) :
    Spec.vecVal (spt (B := B) m hm (.posX h) rfl) = posVec h (DX m hm) (DY m hm) := by
  funext d
  rw [Spec.vecVal, coordVal_eq m hm hB _ _ rfl ((dim_iff _).mp d.2)]
  rcases dims_cases m hm d with ⟨c, rfl⟩ | rfl | rfl <;>
    simp [posVec, SmallP, BigP, spt, MTag.lvl]

include hB in
theorem vecVal_posY (h : Fin H) :
    Spec.vecVal (spt (B := B) m hm (.posY h) rfl) = posVec h (DY m hm) (DX m hm) := by
  funext d
  rw [Spec.vecVal, coordVal_eq m hm hB _ _ rfl ((dim_iff _).mp d.2)]
  rcases dims_cases m hm d with ⟨c, rfl⟩ | rfl | rfl <;>
    simp [posVec, SmallP, BigP, spt, MTag.lvl]

include hB in
theorem vecVal_inp : Spec.vecVal (spt m hm (.inp : MTag H B) rfl) = 0 := by
  funext d
  rw [Spec.vecVal, coordVal_eq m hm hB _ _ rfl ((dim_iff _).mp d.2)]
  simp [SmallP, BigP, spt]

end Vecs

end Proof
