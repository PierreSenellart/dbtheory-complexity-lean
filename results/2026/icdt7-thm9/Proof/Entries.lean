import Proof.Rank

/-!
# The entries of the output matrix
-/

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ThmNine

section Shapes

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A]

theorem num1P_itm (t : Tg) (a a' : A) : Num1P .itm t a a' ↔ t = .hi ∧ BWBit a a' := by
  cases t <;> simp [Num1P]
theorem den1P_itm (t : Tg) (a a' : A) : Den1P .itm t a a' ↔ t = .u := by
  cases t <;> simp [Den1P]
theorem num2P_itm (t : Tg) (a a' : A) : Num2P .itm t a a' ↔ t = .u := by
  cases t <;> simp [Num2P]
theorem den2P_itm (t : Tg) (a a' : A) : Den2P .itm t a a' ↔ t = .e4 ∧ IsBot a' := by
  cases t <;> simp [Den2P]

theorem num1P_pad1 (t : Tg) (a a' : A) : Num1P .pad1 t a a' ↔ t = .u := by
  cases t <;> simp [Num1P]
theorem den1P_pad1 (t : Tg) (a a' : A) : Den1P .pad1 t a a' ↔ t = .e2 ∧ IsBot a' := by
  cases t <;> simp [Den1P]
theorem num2P_pad1 (t : Tg) (a a' : A) : ¬ Num2P .pad1 t a a' := by
  cases t <;> simp [Num2P]
theorem den2P_pad1 (t : Tg) (a a' : A) : Den2P .pad1 t a a' ↔ t = .u := by
  cases t <;> simp [Den2P]

theorem num1P_pad2 (t : Tg) (a a' : A) : Num1P .pad2 t a a' ↔ t = .u := by
  cases t <;> simp [Num1P]
theorem den1P_pad2 (t : Tg) (a a' : A) : Den1P .pad2 t a a' ↔ t = .e2 ∧ IsBot a' := by
  cases t <;> simp [Den1P]
theorem num2P_pad2 (t : Tg) (a a' : A) : ¬ Num2P .pad2 t a a' := by
  cases t <;> simp [Num2P]
theorem den2P_pad2 (t : Tg) (a a' : A) : Den2P .pad2 t a a' ↔ t = .u := by
  cases t <;> simp [Den2P]

theorem num1P_tgt (t : Tg) (a a' : A) : Num1P .tgt t a a' ↔ t = .u := by
  cases t <;> simp [Num1P]
theorem den1P_tgt (t : Tg) (a a' : A) : Den1P .tgt t a a' ↔ t = .e3 ∧ IsBot a' := by
  cases t <;> simp [Den1P]
theorem num2P_tgt (t : Tg) (a a' : A) : Num2P .tgt t a a' ↔ t = .hi ∧ BWTgt a' := by
  cases t <;> simp [Num2P]
theorem den2P_tgt (t : Tg) (a a' : A) : Den2P .tgt t a a' ↔ t = .u := by
  cases t <;> simp [Den2P]

end Shapes

section BinNum

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
  {a₀ : A} (h₀ : IsBot a₀)

theorem binNum_single (b : interp.MapRel A → Prop) (q : interp.MapRel A)
    (h : ∀ p, Spec.PSPosn p ∧ b p ↔ p = q) :
    binNum Spec.PSLe Spec.PSPosn b = 2 ^ rk q := by
  have : {p | Spec.PSPosn p ∧ b p} = {q} := Set.ext fun p => h p
  rw [binNum, this, finsum_mem_singleton]; rfl

theorem binNum_none (b : interp.MapRel A → Prop) (h : ∀ p, ¬ b p) :
    binNum Spec.PSLe Spec.PSPosn b = 0 := by
  rw [binNum_congr (b' := fun _ => False) fun p => iff_false_intro (h p)]
  exact binNum_bot _ _

include h₀ in
theorem binNum_hi (b : interp.MapRel A → Prop) (B : A → Prop)
    (h : ∀ p, b p ↔ tag p = .hi ∧ B (pt p)) :
    binNum Spec.PSLe Spec.PSPosn b = 2 * binNum BWLe BWPosn B := by
  have hset : {p | Spec.PSPosn p ∧ b p} = hiOf h₀ '' {a | BWPosn a ∧ B a} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, h, posn_iff]
    constructor
    · rintro ⟨-, ht, hB⟩
      have hd := dom_pt p
      rw [ht] at hd
      refine ⟨pt p, ⟨hd, hB⟩, ?_⟩
      rw [hiOf_pos h₀ hd]
      exact out_ext_iff.mpr ⟨ht.symm, rfl⟩
    · rintro ⟨a, ⟨ha, hB⟩, rfl⟩
      rw [hiOf_pos h₀ ha]
      exact ⟨by simp [Tg.IsCol, Tg.idx], rfl, hB⟩
  have hinj : Set.InjOn (hiOf h₀) {a | BWPosn a ∧ B a} :=
    Set.InjOn.mono (fun q hq => (show BWPosn q ∧ B q from hq).1) (hiOf_injOn h₀)
  rw [binNum, hset, finsum_mem_image hinj, binNum, mul_finsum_mem]
  refine finsum_mem_congr rfl fun a ha => ?_
  have ha' : BWPosn a := (show BWPosn a ∧ B a from ha).1
  change 2 ^ rk (hiOf h₀ a) = _
  rw [rk_hiOf h₀ ha', pow_succ, mul_comm]

include h₀ in
theorem posn_u_iff (p : interp.MapRel A) : Spec.PSPosn p ∧ tag p = .u ↔ p = uPt h₀ := by
  constructor
  · rintro ⟨-, h⟩; exact eq_uPt_of_tag h₀ h
  · rintro rfl; exact ⟨by rw [posn_iff]; simp [Tg.IsCol, Tg.idx], rfl⟩

omit [Finite A] in
include h₀ in
theorem posn_e_iff (t : Tg) (ht : ∀ a : A, DomP t a) (htc : ¬ t.IsCol) (p : interp.MapRel A) :
    Spec.PSPosn p ∧ (tag p = t ∧ IsBot (pt p)) ↔ p = ePt (a₀ := a₀) t ht := by
  constructor
  · rintro ⟨-, h, hb⟩; exact out_ext_iff.mpr ⟨h, isBot_eq hb h₀⟩
  · rintro rfl; exact ⟨by rw [posn_iff]; exact htc, rfl, h₀⟩

include h₀ in
theorem binNum_u (b : interp.MapRel A → Prop) (h : ∀ p, b p ↔ tag p = .u) :
    binNum Spec.PSLe Spec.PSPosn b = 1 := by
  rw [binNum_single b (uPt h₀) fun p => by rw [h]; exact posn_u_iff h₀ p, rk_uPt h₀, pow_zero]

include h₀ in
theorem binNum_e (t : Tg) (ht : ∀ a : A, DomP t a) (htc : ¬ t.IsCol)
    (b : interp.MapRel A → Prop) (h : ∀ p, b p ↔ tag p = t ∧ IsBot (pt p)) :
    binNum Spec.PSLe Spec.PSPosn b = 2 ^ rk (ePt (a₀ := a₀) t ht) :=
  binNum_single b _ fun p => by rw [h]; exact posn_e_iff h₀ t ht htc p

end BinNum

section Entries

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
  {a₀ : A} (h₀ : IsBot a₀)

/-- The rank of the minimum of the extra block `t`. -/
noncomputable def rE (a₀ : A) (t : Tg) (ht : ∀ a : A, DomP t a) : ℕ := rk (ePt (a₀ := a₀) t ht)

/-- The rank of the minimum of the block `e2`. -/
noncomputable def r2 (a₀ : A) : ℕ := rE a₀ .e2 fun _ => trivial
/-- The rank of the minimum of the block `e3`. -/
noncomputable def r3 (a₀ : A) : ℕ := rE a₀ .e3 fun _ => trivial
/-- The rank of the minimum of the block `e4`. -/
noncomputable def r4 (a₀ : A) : ℕ := rE a₀ .e4 fun _ => trivial

open Classical in
theorem ratOf_eval {neg : Prop} {num den : interp.MapRel A → Prop} {n d : ℕ}
    (hn : binNum Spec.PSLe Spec.PSPosn num = n) (hd : binNum Spec.PSLe Spec.PSPosn den = d) :
    Spec.ratOf neg num den = (if neg then -1 else 1) * (n : ℚ) / (d : ℚ) := by
  unfold Spec.ratOf; rw [hn, hd]

include h₀ in
theorem entry1_itm (a : A) (h : BWItem a) :
    Spec.entry1 (mk .itm a h) = 2 * (BWWeight a : ℚ) := by
  have hneg : ¬ Spec.PSNeg1 (mk .itm a h) := by rw [neg1_iff]; simp
  unfold Spec.entry1
  rw [ratOf_eval (binNum_hi h₀ _ (fun p => BWBit a p)
      (fun p => by rw [num1_iff, tag_mk, pt_mk, num1P_itm]))
    (binNum_u h₀ _ (fun p => by rw [den1_iff, tag_mk, den1P_itm])), if_neg hneg]
  simp [BWWeight]

include h₀ in
theorem entry2_itm (a : A) (h : BWItem a) :
    Spec.entry2 (mk .itm a h) = -1 / 2 ^ r4 a₀ := by
  have hneg : Spec.PSNeg2 (mk .itm a h) := by rw [neg2_iff]; simp
  unfold Spec.entry2
  rw [ratOf_eval (binNum_u h₀ _ (fun p => by rw [num2_iff, tag_mk, num2P_itm]))
    (binNum_e h₀ .e4 (fun _ => trivial) (by simp [Tg.IsCol, Tg.idx]) _
      (fun p => by rw [den2_iff, tag_mk, den2P_itm])), if_pos hneg]
  simp [r4, rE]

include h₀ in
theorem entry1_pad (t : Tg) (ht : t = .pad1 ∨ t = .pad2) (a : A) (h : DomP t a) :
    Spec.entry1 (mk t a h) = 1 / 2 ^ r2 a₀ := by
  have hneg : ¬ Spec.PSNeg1 (mk t a h) := by rw [neg1_iff]; rcases ht with rfl | rfl <;> simp
  unfold Spec.entry1
  rcases ht with rfl | rfl
  · rw [ratOf_eval (binNum_u h₀ _ (fun p => by rw [num1_iff, tag_mk, num1P_pad1]))
      (binNum_e h₀ .e2 (fun _ => trivial) (by simp [Tg.IsCol, Tg.idx]) _
        (fun p => by rw [den1_iff, tag_mk, den1P_pad1])), if_neg hneg]
    simp [r2, rE]
  · rw [ratOf_eval (binNum_u h₀ _ (fun p => by rw [num1_iff, tag_mk, num1P_pad2]))
      (binNum_e h₀ .e2 (fun _ => trivial) (by simp [Tg.IsCol, Tg.idx]) _
        (fun p => by rw [den1_iff, tag_mk, den1P_pad2])), if_neg hneg]
    simp [r2, rE]

include h₀ in
theorem entry2_pad (t : Tg) (ht : t = .pad1 ∨ t = .pad2) (a : A) (h : DomP t a) :
    Spec.entry2 (mk t a h) = 0 := by
  unfold Spec.entry2
  rcases ht with rfl | rfl
  · rw [ratOf_eval (binNum_none _ (fun p => by rw [num2_iff, tag_mk]; exact num2P_pad1 _ _ _))
      (binNum_u h₀ _ (fun p => by rw [den2_iff, tag_mk, den2P_pad1]))]
    simp
  · rw [ratOf_eval (binNum_none _ (fun p => by rw [num2_iff, tag_mk]; exact num2P_pad2 _ _ _))
      (binNum_u h₀ _ (fun p => by rw [den2_iff, tag_mk, den2P_pad2]))]
    simp

/-- The target column. -/
def tgtPt : interp.MapRel A := mk .tgt a₀ h₀

theorem entry1_tgt : Spec.entry1 (tgtPt h₀) = -1 / 2 ^ r3 a₀ := by
  have hneg : Spec.PSNeg1 (tgtPt h₀) := by rw [neg1_iff]; rfl
  unfold Spec.entry1
  rw [ratOf_eval (binNum_u h₀ _ (fun p => by rw [num1_iff, tgtPt, tag_mk, num1P_tgt]))
    (binNum_e h₀ .e3 (fun _ => trivial) (by simp [Tg.IsCol, Tg.idx]) _
      (fun p => by rw [den1_iff, tgtPt, tag_mk, den1P_tgt])), if_pos hneg]
  simp [r3, rE]

theorem entry2_tgt : Spec.entry2 (tgtPt h₀) = 2 * (BWTarget A : ℚ) := by
  have hneg : ¬ Spec.PSNeg2 (tgtPt h₀) := by rw [neg2_iff]; simp [tgtPt]
  unfold Spec.entry2
  rw [ratOf_eval (binNum_hi h₀ _ (fun p => BWTgt p)
      (fun p => by rw [num2_iff, tgtPt, tag_mk, num2P_tgt]))
    (binNum_u h₀ _ (fun p => by rw [den2_iff, tgtPt, tag_mk, den2P_tgt])), if_neg hneg]
  simp [BWTarget]

end Entries

end ThmNine
