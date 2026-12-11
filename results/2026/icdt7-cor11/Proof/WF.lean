import Proof.Points

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The output is well-formed

When the order `le` of the instance is linear and at most one row is selected, the output
satisfies `Spec.WF`.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

namespace Cor11

open Tg

variable {n : ℕ} {spec : Fin n → RowSpec} {sel : Fin n → Bool}
variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A]

section WF

variable (hlin : IsLinOrd (BWLe (A := A)))
include hlin

theorem withinP_refl (t : Tg n) (a : A) : withinP t a a := by
  cases t <;> simp [withinP, hlin.1 a]

theorem withinP_trans (t : Tg n) {a b c : A} (h1 : withinP t a b) (h2 : withinP t b c) :
    withinP t a c := by
  cases t <;> simp_all [withinP]
  · exact le_trans h1 h2
  · exact hlin.2.1 _ _ _ h1 h2
  · exact le_trans h1 h2

theorem withinP_total (t : Tg n) (a b : A) : withinP t a b ∨ withinP t b a := by
  cases t <;> simp [withinP]
  · exact le_total a b
  · exact hlin.2.2.2 a b
  · exact le_total a b

theorem withinP_antisymm (t : Tg n) {a b : A} (hd : domP t a) (hd' : domP t b)
    (h1 : withinP t a b) (h2 : withinP t b a) : a = b := by
  cases t <;> simp_all [withinP, domP]
  all_goals first
    | exact le_antisymm h1 h2
    | exact hlin.2.2.1 _ _ h1 h2
    | exact le_antisymm (hd b) (hd' a)

end WF

/-- **The output is well-formed.** -/
theorem out_wf (hlin : IsLinOrd (BWLe (A := A)))
    (hsel : ∀ r r', sel r = true → sel r' = true → r = r') :
    WF ((interp n spec sel).MapRel A) := by
  refine ⟨fun x => ?_, fun x y z hxy hyz => ?_, fun x y hxy hyx => ?_, fun x y => ?_,
    fun x => ?_, fun x hx => ?_, fun x y hx hy => ?_, fun x y h => ?_, fun x y h => ?_,
    fun x y z h => ?_, fun x y z h => ?_, fun x y hx hy => ?_⟩
  · exact (mxLe_iff x x).mpr (Or.inr ⟨rfl, withinP_refl hlin _ _⟩)
  · rw [mxLe_iff] at hxy hyz ⊢
    rcases hxy with h1 | ⟨h1, h1'⟩ <;> rcases hyz with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · refine Or.inr ⟨h1.trans h2, withinP_trans hlin _ h1' ?_⟩
      rw [h1]; exact h2'
  · rw [mxLe_iff] at hxy hyx
    rcases hxy with h1 | ⟨h1, h1'⟩
    · rcases hyx with h2 | ⟨h2, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · rw [h2] at h1; exact absurd h1 (lt_irrefl _)
    · rcases hyx with h2 | ⟨-, h2'⟩
      · rw [h1] at h2; exact absurd h2 (lt_irrefl _)
      · refine (ext_iff' x y).mpr ⟨h1, withinP_antisymm hlin (tg x) (dom_pt x) ?_ h1' ?_⟩
        · rw [h1]; exact dom_pt y
        · rw [h1]; exact h2'
  · rw [mxLe_iff, mxLe_iff]
    rcases lt_trichotomy (key (tg x)) (key (tg y)) with h | h | h
    · exact Or.inl (Or.inl h)
    · have ht := key_injective h
      rcases withinP_total hlin (tg x) (pt x) (pt y) with h' | h'
      · exact Or.inl (Or.inr ⟨ht, h'⟩)
      · exact Or.inr (Or.inr ⟨ht.symm, ht ▸ h'⟩)
    · exact Or.inr (Or.inl h)
  · rw [mxRow_iff, mxCol_iff, mxPos_iff]
    cases tg x <;> simp [isRow, isCol, isPos]
  · obtain ⟨r, hr, -⟩ := (mxSel_iff x).mp hx
    rw [mxRow_iff, hr]; rfl
  · obtain ⟨r, hr, hs⟩ := (mxSel_iff x).mp hx
    obtain ⟨r', hr', hs'⟩ := (mxSel_iff y).mp hy
    have := hsel r r' hs hs'
    subst this
    have hdx := dom_pt x
    have hdy := dom_pt y
    rw [hr] at hdx
    rw [hr'] at hdy
    exact eq_of_bot (hr.trans hr'.symm) hdx hdy
  · rw [mxNumNeg_iff] at h
    rw [mxRow_iff, mxCol_iff]
    unfold negP at h
    cases hx : tg x with
    | row r =>
      rw [hx] at h
      simp only at h
      cases hy : tg y <;> simp_all [entOf, isRow, isCol]
    | _ => rw [hx] at h; exact h.elim
  · exact absurd h (mxDenNeg_iff x y)
  · rw [mxNumBit_iff] at h
    rw [mxRow_iff, mxCol_iff, mxPos_iff]
    unfold bitP at h
    cases hx : tg x with
    | row r =>
      rw [hx] at h
      simp only at h
      refine ⟨rfl, ?_, ?_⟩
      · cases hy : tg y <;> simp_all [entOf, isCol]
      · cases he : entOf (spec r) (tg y) with
        | none => rw [he] at h; exact h.elim
        | some e =>
          rw [he] at h
          simp only at h
          have hz : tg z = low ∨ tg z = ipos ∨ tg z = top := by
            cases hm : e.mag <;> rw [hm] at h <;> simp only [magP, dblP] at h <;> tauto
          rcases hz with hz | hz | hz <;> rw [hz] <;> rfl
    | _ => rw [hx] at h; exact h.elim
  · obtain ⟨h1, h2, h3⟩ := (mxDenBit_iff x y z).mp h
    rw [mxRow_iff, mxCol_iff, mxPos_iff, h3]
    exact ⟨h1, h2, rfl⟩
  · have hr := (mxRow_iff x).mp hx
    have hb : IsBot (pt x) := by
      have := dom_pt x
      cases h : tg x <;> simp_all [isRow, domP]
    refine ⟨mk low (pt x) hb, (mxPos_iff _).mpr rfl, (mxDenBit_iff _ _ _).mpr
      ⟨hr, (mxCol_iff y).mp hy, rfl⟩⟩

end Cor11
