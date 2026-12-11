import Proof.Decomp
import Proof.Arith

/-!
# Which sets of columns are counted
-/

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ThmNine

section Cond

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
  {a₀ : A} (h₀ : IsBot a₀)

theorem finsum_const_q (Z : Set A) (k : ℚ) : (∑ᶠ a ∈ Z, k) = (Z.ncard : ℚ) * k := by
  have h1 : (((∑ᶠ a ∈ Z, (1 : ℕ)) : ℕ) : ℚ) = ∑ᶠ a ∈ Z, (((1 : ℕ)) : ℚ) :=
    Nat.cast_finsum_mem (Set.toFinite Z) _
  rw [finsum_one] at h1
  rw [h1, finsum_mem_mul]
  simp

/-- The total weight of a set of items. -/
noncomputable def wt (S : A → Prop) : ℕ := ∑ᶠ a ∈ {a | S a}, BWWeight a

include h₀ in
theorem sum1_gS (S Z1 Z2 : A → Prop) (b : Bool) (hS : ∀ a, S a → BWItem a) :
    (∑ᶠ x ∈ {x | gS S Z1 Z2 b x}, Spec.entry1 x) =
      2 * (wt S : ℚ) + (({a | Z1 a}.ncard : ℚ) * (1 / 2 ^ r2 a₀) +
        (({a | Z2 a}.ncard : ℚ) * (1 / 2 ^ r2 a₀) + if b then -1 / 2 ^ r3 a₀ else 0)) := by
  rw [finsum_gS h₀ S Z1 Z2 b hS]
  have hI : (∑ᶠ a ∈ {a | S a}, Spec.entry1 (itmOf h₀ a)) = 2 * (wt S : ℚ) := by
    rw [wt, Nat.cast_finsum_mem (Set.toFinite _), mul_finsum_mem]
    refine finsum_mem_congr rfl fun a ha => ?_
    rw [itmOf_pos h₀ (hS a ha), entry1_itm h₀]
  have h1 : (∑ᶠ a ∈ {a | Z1 a}, Spec.entry1 (p1Of a)) =
      ({a | Z1 a}.ncard : ℚ) * (1 / 2 ^ r2 a₀) := by
    rw [← finsum_const_q]
    exact finsum_mem_congr rfl fun a _ => entry1_pad h₀ .pad1 (Or.inl rfl) a trivial
  have h2 : (∑ᶠ a ∈ {a | Z2 a}, Spec.entry1 (p2Of a)) =
      ({a | Z2 a}.ncard : ℚ) * (1 / 2 ^ r2 a₀) := by
    rw [← finsum_const_q]
    exact finsum_mem_congr rfl fun a _ => entry1_pad h₀ .pad2 (Or.inr rfl) a trivial
  rw [hI, h1, h2, entry1_tgt h₀]

include h₀ in
theorem sum2_gS (S Z1 Z2 : A → Prop) (b : Bool) (hS : ∀ a, S a → BWItem a) :
    (∑ᶠ x ∈ {x | gS S Z1 Z2 b x}, Spec.entry2 x) =
      ({a | S a}.ncard : ℚ) * (-1 / 2 ^ r4 a₀) +
        (0 + (0 + if b then 2 * (BWTarget A : ℚ) else 0)) := by
  rw [finsum_gS h₀ S Z1 Z2 b hS]
  have hI : (∑ᶠ a ∈ {a | S a}, Spec.entry2 (itmOf h₀ a)) =
      ({a | S a}.ncard : ℚ) * (-1 / 2 ^ r4 a₀) := by
    rw [← finsum_const_q]
    refine finsum_mem_congr rfl fun a ha => ?_
    rw [itmOf_pos h₀ (hS a ha), entry2_itm h₀]
  have h1 : (∑ᶠ a ∈ {a | Z1 a}, Spec.entry2 (p1Of a)) = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun a _ => entry2_pad h₀ .pad1 (Or.inl rfl) a trivial
  have h2 : (∑ᶠ a ∈ {a | Z2 a}, Spec.entry2 (p2Of a)) = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun a _ => entry2_pad h₀ .pad2 (Or.inr rfl) a trivial
  rw [hI, h1, h2, entry2_tgt h₀]

include h₀ in
theorem ranks : Nat.card A ≤ r2 a₀ ∧ r2 a₀ + Nat.card A ≤ r3 a₀ ∧
    r3 a₀ + Nat.card A ≤ r4 a₀ := by
  have s1 := rk_step h₀ .e1 .e2 (fun _ => trivial) (fun _ => trivial)
    (by simp [Tg.IsCol, Tg.idx]) (by simp) (by simp [Tg.idx])
  have s2 := rk_step h₀ .e2 .e3 (fun _ => trivial) (fun _ => trivial)
    (by simp [Tg.IsCol, Tg.idx]) (by simp) (by simp [Tg.idx])
  have s3 := rk_step h₀ .e3 .e4 (fun _ => trivial) (fun _ => trivial)
    (by simp [Tg.IsCol, Tg.idx]) (by simp) (by simp [Tg.idx])
  refine ⟨?_, s2, s3⟩
  exact le_trans (Nat.le_add_left _ _) s1

theorem wt_empty : wt (fun _ : A => False) = 0 := by
  simp [wt]

include h₀ in
/-- **Which sets of columns are counted.** -/
theorem counted_gS (S Z1 Z2 : A → Prop) (b : Bool) (hS : ∀ a, S a → BWItem a) :
    ((∑ᶠ x ∈ {x | gS S Z1 Z2 b x}, Spec.entry1 x) ≤
        ∑ᶠ x ∈ {x | gS S Z1 Z2 b x}, Spec.entry2 x) ↔
      (if b then (wt S < BWTarget A ∨ (wt S = BWTarget A ∧ (∀ a, ¬ Z1 a) ∧ ∀ a, ¬ Z2 a))
        else ((∀ a, ¬ S a) ∧ (∀ a, ¬ Z1 a) ∧ ∀ a, ¬ Z2 a)) := by
  have hN : 1 ≤ Nat.card A := Nat.one_le_iff_ne_zero.mpr
    (Nat.card_ne_zero.mpr ⟨⟨a₀⟩, inferInstance⟩)
  have hne : ∀ Z : A → Prop, {a | Z a}.ncard = 0 ↔ ∀ a, ¬ Z a := fun Z => by
    rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]; rfl
  obtain ⟨h2, h3, h4⟩ := ranks h₀
  rw [sum1_gS h₀ S Z1 Z2 b hS, sum2_gS h₀ S Z1 Z2 b hS,
    arith hN (Set.ncard_le_card _) (Set.ncard_le_card _) (Set.ncard_le_card _) h2 h3 h4
      (fun hs => by
        have : S = fun _ => False := funext fun a => propext (iff_false_intro ((hne S).mp hs a))
        rw [this, wt_empty]) b]
  cases b <;> simp only [if_true, Bool.false_eq_true, if_false, hne]

end Cond

end ThmNine
