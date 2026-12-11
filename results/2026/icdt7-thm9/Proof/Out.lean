import Proof.Interp

/-!
# The output structure: points, and the relations read on them
-/

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ThmNine

section Out

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A]

instance [Finite A] : Finite (interp.MapRel A) := interp.mapRel_finite A

/-- The tag of an output point. -/
def tag (x : interp.MapRel A) : Tg := x.1.1

/-- The input element carrying an output point. -/
def pt (x : interp.MapRel A) : A := x.1.2 0

theorem dom_pt (x : interp.MapRel A) : DomP (tag x) (pt x) :=
  (realize_domF (A := A) x.1.1 x.1.2).mp x.2

/-- The output point of a tag and an element. -/
def mk (t : Tg) (a : A) (h : DomP t a) : interp.MapRel A :=
  ⟨(t, fun _ => a), (realize_domF t (fun _ => a)).mpr h⟩

@[simp] theorem tag_mk (t : Tg) (a : A) (h : DomP t a) : tag (mk t a h) = t := rfl
@[simp] theorem pt_mk (t : Tg) (a : A) (h : DomP t a) : pt (mk t a h) = a := rfl

theorem out_ext_iff {x y : interp.MapRel A} : x = y ↔ tag x = tag y ∧ pt x = pt y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨t, w⟩, hw⟩ := x
    obtain ⟨⟨t', w'⟩, hw'⟩ := y
    simp only [tag, pt] at h1 h2
    subst h1
    have : w = w' := funext fun j => by rw [Subsingleton.elim j 0]; exact h2
    subst this
    rfl

theorem eta (x : interp.MapRel A) : mk (tag x) (pt x) (dom_pt x) = x :=
  out_ext_iff.mpr ⟨rfl, rfl⟩

theorem mk_inj {t t' : Tg} {a a' : A} {h h'} : mk t a h = mk t' a' h' ↔ t = t' ∧ a = a' :=
  out_ext_iff

theorem le_iff (x y : interp.MapRel A) :
    Spec.PSLe x y ↔ LeP (tag x) (tag y) (pt x) (pt y) := by
  change (leF (tag x) (tag y)).Realize _ ↔ _
  rw [realize_leF]; rfl

theorem col_iff (x : interp.MapRel A) : Spec.PSCol x ↔ (tag x).IsCol := by
  change (if (tag x).IsCol then ⊤ else ⊥ : SL.Formula _).Realize _ ↔ _
  split_ifs with h <;> simp [h]

theorem posn_iff (x : interp.MapRel A) : Spec.PSPosn x ↔ ¬ (tag x).IsCol := by
  change (if (tag x).IsCol then ⊥ else ⊤ : SL.Formula _).Realize _ ↔ _
  split_ifs with h <;> simp [h]

theorem neg1_iff (x : interp.MapRel A) : Spec.PSNeg1 x ↔ tag x = .tgt := by
  change (if tag x = .tgt then ⊤ else ⊥ : SL.Formula _).Realize _ ↔ _
  split_ifs with h <;> simp [h]

theorem neg2_iff (x : interp.MapRel A) : Spec.PSNeg2 x ↔ tag x = .itm := by
  change (if tag x = .itm then ⊤ else ⊥ : SL.Formula _).Realize _ ↔ _
  split_ifs with h <;> simp [h]

theorem num1_iff (x p : interp.MapRel A) :
    Spec.PSNum1 x p ↔ Num1P (tag x) (tag p) (pt x) (pt p) := by
  change (num1F (tag x) (tag p)).Realize _ ↔ _
  rw [realize_num1F]; rfl

theorem den1_iff (x p : interp.MapRel A) :
    Spec.PSDen1 x p ↔ Den1P (tag x) (tag p) (pt x) (pt p) := by
  change (den1F (tag x) (tag p)).Realize _ ↔ _
  rw [realize_den1F]; rfl

theorem num2_iff (x p : interp.MapRel A) :
    Spec.PSNum2 x p ↔ Num2P (tag x) (tag p) (pt x) (pt p) := by
  change (num2F (tag x) (tag p)).Realize _ ↔ _
  rw [realize_num2F]; rfl

theorem den2_iff (x p : interp.MapRel A) :
    Spec.PSDen2 x p ↔ Den2P (tag x) (tag p) (pt x) (pt p) := by
  change (den2F (tag x) (tag p)).Realize _ ↔ _
  rw [realize_den2F]; rfl

end Out

end ThmNine
