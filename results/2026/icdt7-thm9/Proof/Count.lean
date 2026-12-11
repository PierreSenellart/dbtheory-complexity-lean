import Proof.Cond

/-!
# The count of the output structure
-/

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ThmNine

section Count

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
  {a₀ : A} (h₀ : IsBot a₀)

variable (A) in
/-- Sets of items. -/
abbrev S1 : Type := {S : A → Prop // ∀ a, S a → BWItem a}

variable (A) in
/-- The data of a set of columns. -/
abbrev Sel : Type := S1 A × (A → Prop) × (A → Prop) × Bool

/-- The set of columns of a datum. -/
def gSel (s : Sel A) : interp.MapRel A → Prop := gS s.1.1 s.2.1 s.2.2.1 s.2.2.2

theorem gSel_col (s : Sel A) (x : interp.MapRel A) (h : gSel s x) : Spec.PSCol x := by
  rw [col_iff]
  unfold gSel gS at h
  generalize tag x = t at h
  cases t <;> first | exact absurd h id | simp [Tg.IsCol, Tg.idx]

open Classical in
/-- Sets of columns are data. -/
noncomputable def colEquiv : {X : interp.MapRel A → Prop // ∀ x, X x → Spec.PSCol x} ≃ Sel A where
  toFun X := (⟨fun a => ∃ h : BWItem a, X.1 (mk .itm a h), fun _ ⟨h, _⟩ => h⟩,
    fun a => X.1 (p1Of a), fun a => X.1 (p2Of a), decide (X.1 (tgtPt h₀)))
  invFun s := ⟨gSel s, gSel_col s⟩
  left_inv X := by
    refine Subtype.ext (funext fun x => propext ?_)
    rw [← eta x]
    generalize tag x = t, pt x = a, dom_pt x = hd
    cases t
    · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hd, h⟩⟩
    · exact Iff.rfl
    · exact Iff.rfl
    · change decide _ = true ↔ _
      rw [decide_eq_true_iff]
      have : mk Tg.tgt a hd = tgtPt h₀ := mk_inj.mpr ⟨rfl, isBot_eq hd h₀⟩
      rw [this]
    all_goals
      refine iff_of_false (fun h => h) fun h => ?_
      have := X.2 _ h
      rw [col_iff] at this
      simp [Tg.IsCol, Tg.idx] at this
  right_inv s := by
    obtain ⟨⟨S, hS⟩, Z1, Z2, b⟩ := s
    refine Prod.ext (Subtype.ext (funext fun a => propext ?_)) (Prod.ext rfl (Prod.ext rfl ?_))
    · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hS a h, h⟩⟩
    · cases b <;> simp [gSel, gS, tgtPt]

/-- The counting condition on data. -/
def CondSel (s : Sel A) : Prop :=
  if s.2.2.2 then (wt s.1.1 < BWTarget A ∨
      (wt s.1.1 = BWTarget A ∧ (∀ a, ¬ s.2.1 a) ∧ ∀ a, ¬ s.2.2.1 a))
    else ((∀ a, ¬ s.1.1 a) ∧ (∀ a, ¬ s.2.1 a) ∧ ∀ a, ¬ s.2.2.1 a)

include h₀ in
theorem problem_eq_card :
    Spec.problem (interp.MapRel A) = Nat.card {s : Sel A // CondSel s} := by
  change Nat.card {X // Spec.Counted _ X} = _
  unfold Spec.Counted
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _)]
  refine (Nat.card_congr (((colEquiv h₀).symm.subtypeEquiv fun s => Iff.rfl).symm)).trans ?_
  refine Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_)
  exact counted_gS h₀ s.1.1 s.2.1 s.2.2.1 s.2.2.2 s.1.2

end Count

end ThmNine
