import Proof.Interp
import Proof.BinFacts

/-!
# The interpreted structure: order, well-formedness, numbers
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace WRed

theorem WTag.idx_eq_iff {t t' : WTag} : t.idx = t'.idx ↔ t = t' :=
  ⟨WTag.idx_inj, fun h => h ▸ rfl⟩

section Typing

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

omit [LinearOrder A] in
theorem adjS_comm (a b : A) : AdjS a b ↔ AdjS b a := or_comm

theorem numSem_symm (t₁ t₂ t₃ : WTag) (a b c : A) :
    NumSem t₁ t₂ t₃ a b c ↔ NumSem t₂ t₁ t₃ b a c := by
  cases t₁ <;> cases t₂ <;> cases t₃ <;>
    simp only [NumSem, adjS_comm a b, ne_comm (a := a), or_comm (a := c < a),
      and_comm (a := MGMarked a)]

theorem numSem_typed {t₁ t₂ t₃ : WTag} {a b c : A} (h : NumSem t₁ t₂ t₃ a b c) :
    IsPt t₁ a ∧ IsPt t₂ b ∧ ¬IsPt t₃ c := by
  cases t₁ <;> cases t₂ <;> cases t₃ <;> simp_all [NumSem, IsPt]

/-! ### The order -/

open Classical in
/-- The sort key of an element: points before positions, then tag, then
coordinate. -/
noncomputable def key (x : interp.Map A) : ℕ × (ℕ × A) :=
  (if IsPt x.1 (x.2 0) then 0 else 1, x.1.idx, x.2 0)

private theorem isLinOrd_le' {α : Type} [LinearOrder α] : IsLinOrd (· ≤ · : α → α → Prop) :=
  ⟨fun _ => le_rfl, fun _ _ _ => le_trans, fun _ _ => le_antisymm, le_total⟩

theorem le_iff_key (x y : interp.Map A) :
    Spec.WDLe x y ↔ lexRel (· ≤ ·) (lexRel (· ≤ ·) (· ≤ ·)) (key x) (key y) := by
  obtain ⟨t, a, rfl⟩ := P_cases x
  obtain ⟨t', b, rfl⟩ := P_cases y
  rw [le_iff]
  simp only [key, P_fst, P_snd, lexRel]
  have hx : (t.idx < t'.idx ∨ (t = t' ∧ a ≤ b)) ↔
      ((t.idx ≤ t'.idx ∧ t.idx ≠ t'.idx) ∨ (t.idx = t'.idx ∧ a ≤ b)) := by
    rw [WTag.idx_eq_iff, ← lt_iff_le_and_ne]
  by_cases h1 : IsPt t a <;> by_cases h2 : IsPt t' b <;>
    simp only [h1, h2, ite_true, ite_false, true_and, not_true_eq_false, and_false, false_or,
      not_false_eq_true, and_true, or_false, le_refl, ne_eq, zero_le_one, zero_ne_one,
      one_ne_zero, false_and, hx]
  simp

omit [LinearOrder A] in
theorem key_injective : Function.Injective (key (A := A)) := by
  intro x y h
  obtain ⟨t, a, rfl⟩ := P_cases x
  obtain ⟨t', b, rfl⟩ := P_cases y
  simp only [key, P_fst, P_snd, Prod.mk.injEq] at h
  exact P_inj.mpr ⟨WTag.idx_inj h.2.1, h.2.2⟩

theorem isLinOrd : IsLinOrd (Spec.WDLe (A := interp.Map A)) :=
  isLinOrd_of_key (isLinOrd_lexRel isLinOrd_le' (isLinOrd_lexRel isLinOrd_le' isLinOrd_le'))
    key key_injective le_iff_key

/-- The interpreted structure is well formed. -/
theorem wf : Spec.WF (interp.Map A) := by
  refine ⟨fun x => ?_, isLinOrd, fun x y hx hy => ?_, fun x y z h => ?_, fun x y z h => ?_,
    fun x h => ?_, fun x h => ?_⟩
  · obtain ⟨t, a, rfl⟩ := P_cases x
    rw [pt_iff, pos_iff]
    tauto
  · obtain ⟨t, a, rfl⟩ := P_cases x
    obtain ⟨t', b, rfl⟩ := P_cases y
    rw [pt_iff] at hx
    rw [pos_iff] at hy
    rw [le_iff]
    exact Or.inl ⟨hx, hy⟩
  · obtain ⟨t, a, rfl⟩ := P_cases x
    obtain ⟨t', b, rfl⟩ := P_cases y
    obtain ⟨s, c, rfl⟩ := P_cases z
    rw [num_iff] at h
    rw [pt_iff, pt_iff, pos_iff]
    exact numSem_typed h
  · obtain ⟨t, a, rfl⟩ := P_cases x
    obtain ⟨t', b, rfl⟩ := P_cases y
    obtain ⟨s, c, rfl⟩ := P_cases z
    rw [den_iff] at h
    rw [pt_iff, pt_iff, pos_iff]
    obtain ⟨rfl, h1, h2, -⟩ := h
    exact ⟨h1, h2, isPt_pg c⟩
  · obtain ⟨t, a, rfl⟩ := P_cases x
    rw [thNum_iff] at h
    rw [pos_iff]
    rcases h with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · obtain ⟨t, a, rfl⟩ := P_cases x
    rw [thDen_iff] at h
    rw [pos_iff]
    obtain ⟨rfl, -⟩ := h
    simp

/-- Strictly below a position, among positions. -/
theorem lt_pos_iff {t t' : WTag} {c b : A} (hc : ¬IsPt t c) (hb : ¬IsPt t' b) :
    (Spec.WDLe (P t c) (P t' b) ∧ P t c ≠ P t' b) ↔ (t.idx < t'.idx ∨ (t = t' ∧ c < b)) := by
  rw [le_iff, Ne, P_inj]
  simp only [hc, hb, false_and, not_false_eq_true, and_self, or_true, true_and, false_or]
  constructor
  · rintro ⟨h | ⟨rfl, h⟩, hne⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, lt_of_le_of_ne h fun he => hne ⟨rfl, he⟩⟩
  · rintro (h | ⟨rfl, h⟩)
    · refine ⟨Or.inl h, fun ⟨he, _⟩ => ?_⟩
      rw [he] at h
      exact lt_irrefl _ h
    · exact ⟨Or.inr ⟨rfl, h.le⟩, fun ⟨_, he⟩ => ne_of_lt h he⟩

end Typing

end WRed
