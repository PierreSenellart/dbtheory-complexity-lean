import Proof.Count

/-!
# The count, as a number
-/

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ThmNine

section Card

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] [Finite A]



/-- The empty set of items. -/
def botS : S1 A := ⟨fun _ => False, fun _ h => h.elim⟩

theorem forall_not_iff (Z : A → Prop) : (∀ a, ¬ Z a) ↔ Z = fun _ => False :=
  ⟨fun h => funext fun a => propext (iff_false_intro (h a)), fun h a => by rw [h]; exact id⟩

theorem S1_bot_iff (S : S1 A) : (∀ a, ¬ S.1 a) ↔ S = botS := by
  rw [forall_not_iff]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

theorem wt_botS : wt (botS (A := A)).1 = 0 := wt_empty

theorem sum_if_eq_bot {β : Type} {_ : Fintype β} (b₀ : β) (c : ℕ)
    (inst : ∀ x : β, Decidable (x = b₀)) :
    (∑ x : β, @ite _ (x = b₀) (inst x) c 0) = c := by
  rw [Finset.sum_eq_single b₀ (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

theorem sum_if_eq_botS {_ : Fintype (S1 A)} (inst : ∀ x : S1 A, Decidable (x = botS)) :
    (∑ x : S1 A, @ite ℕ (x = botS) (inst x) 1 0) = 1 :=
  sum_if_eq_bot _ _ _

open Classical in
theorem sum_bool_cond (S : S1 A) (Z1 Z2 : A → Prop) :
    (∑ b : Bool, if CondSel (S, Z1, Z2, b) then 1 else 0) =
      (if wt S.1 < BWTarget A then 1 else 0) +
        (if Z1 = (fun _ => False) then (if Z2 = (fun _ => False) then
          ((if wt S.1 = BWTarget A then 1 else 0) + (if S = botS then 1 else 0)) else 0)
          else 0) := by
  rw [Fintype.sum_bool]
  simp only [CondSel, if_true, Bool.false_eq_true, if_false, S1_bot_iff, forall_not_iff]
  generalize wt S.1 = w
  generalize BWTarget A = T
  by_cases hS : S = botS
  all_goals by_cases h1 : Z1 = (fun _ => False)
  all_goals by_cases h2 : Z2 = (fun _ => False)
  all_goals by_cases hl : w < T
  all_goals by_cases he : w = T
  all_goals simp only [hS, h1, h2, hl, he, if_true, if_false, true_and, and_true, false_and,
    and_false, true_or, or_true, false_or, or_false, not_false_eq_true]
  all_goals first | (simp; done) | omega | (simp_all; done)

theorem card_cond :
    Nat.card {s : Sel A // CondSel s} =
      Nat.card {S : S1 A // wt S.1 < BWTarget A} * (2 ^ Nat.card A * 2 ^ Nat.card A) +
        (Nat.card {S : S1 A // wt S.1 = BWTarget A} + 1) := by
  classical
  haveI : Fintype A := Fintype.ofFinite A
  haveI : Fintype (S1 A) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, sum_bool_cond]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const_zero, Fintype.card_fun, Finset.sum_mul]
  have hP : Fintype.card Prop = 2 := by simp
  rw [hP]
  rw [Finset.sum_congr rfl fun x _ =>
    sum_if_eq_bot (fun _ : A => False) _ (fun _ => Classical.propDecidable _)]
  rw [Finset.sum_add_distrib, sum_if_eq_bot botS 1
    (fun x => @Subtype.instDecidableEq _ _ (fun a b => Classical.propDecidable (a = b)) x botS)]
  have : ∀ x : S1 A, 2 ^ Fintype.card A * (2 ^ Fintype.card A * (if wt x.1 < BWTarget A then 1 else 0)) =
      (if wt x.1 < BWTarget A then 1 else 0) * (2 ^ Fintype.card A * 2 ^ Fintype.card A) :=
    fun x => by ring
  simp only [this, ← Finset.sum_mul]

end Card

end ThmNine
