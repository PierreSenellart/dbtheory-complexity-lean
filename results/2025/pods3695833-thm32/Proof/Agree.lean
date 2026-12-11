import Proof.Interp

/-!
# When do two tuple elements share a value?
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

/-- The position of the base value of a gadget kind. -/
def TK.base : TK → Fin 5
  | .ex => 0 | .ey => 1 | .ez => 2 | .ep => 3

/-- The coordinate of the triple read by the base value of a gadget kind. -/
def TK.bidx : TK → Fin 3
  | .ex => 0 | .ey => 1 | .ez => 2 | .ep => 0

/-- The position of the pivot value of a gadget kind. -/
def TK.piv : TK → Fin 5
  | .ex => 1 | .ey => 2 | .ez => 0 | .ep => 3

set_option linter.unusedSectionVars false

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A]

theorem valOf_g_eq {k k' : TK} {r r' : Fin 3} {v v' : Fin 3 → A} {i : Fin 5}
    (h : valOf (pt (.g k r) v) i = valOf (pt (.g k' r') v') i) :
    r = r' ∧ ((k = k' ∧ v = v') ∨ (k = k' ∧ k ≠ .ep ∧ i = k.base ∧ v k.bidx = v' k.bidx) ∨
      (k ≠ .ep ∧ k' = .ep ∧ i = k.piv ∧ v = v') ∨ (k = .ep ∧ k' ≠ .ep ∧ i = k'.piv ∧ v = v')) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [valOf, pt] at h1 h2
  cases k <;> cases k' <;> fin_cases i <;>
    simp [tv, tc, funext_iff, TK.base, TK.bidx, TK.piv] at h1 h2 ⊢ <;>
    tauto

theorem valOf_iso_g {v v' : Fin 3 → A} {k : TK} {r : Fin 3} {i : Fin 5} :
    valOf (pt .iso v) i ≠ valOf (pt (.g k r) v') i := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [valOf, pt] at h1
  cases k <;> fin_cases i <;> simp [tv] at h1

theorem valOf_iso_iso {v v' : Fin 3 → A} {i : Fin 5}
    (h : valOf (pt .iso v) i = valOf (pt .iso v') i) : v = v' := by
  have h2 := congrArg Prod.snd h
  simpa [valOf, pt, tc] using h2

/-- The value of a gadget tuple at the position of its base value. -/
theorem valOf_base {k : TK} (hk : k ≠ .ep) {r : Fin 3} {v v' : Fin 3 → A}
    (h : v k.bidx = v' k.bidx) :
    valOf (pt (.g k r) v) k.base = valOf (pt (.g k r) v') k.base := by
  cases k <;> simp_all [valOf, pt, tv, tc, TK.base, TK.bidx] <;> rfl

/-- A gadget tuple and the pivot tuple of its gadget share the pivot value. -/
theorem valOf_piv {k : TK} (hk : k ≠ .ep) {r : Fin 3} {v : Fin 3 → A} :
    valOf (pt (.g k r) v) k.piv = valOf (pt (.g .ep r) v) k.piv := by
  cases k <;> simp_all [valOf, pt, tv, tc, TK.piv] <;> rfl

/-- Tuple elements. -/
theorem isTup_cases {x : interp.Map A} (hx : IsTupS x.1 x.2) :
    (∃ k r v, x = pt (.g k r) v ∧ Valid v) ∨ (∃ v, x = pt .iso v ∧ ∀ j, IsBot (v j)) := by
  obtain ⟨s, v⟩ := x
  cases s with
  | g k r => exact Or.inl ⟨k, r, v, rfl, hx⟩
  | iso => exact Or.inr ⟨v, rfl, hx⟩
  | vl r => exact hx.elim
  | mk j => exact hx.elim
  | mb j s => exact hx.elim

/-- The position at which two distinct gadget tuples of kinds `k` and `k'` may agree. -/
def aidx (k k' : TK) : Fin 5 := if k = k' then k.base else if k' = .ep then k.piv else k'.piv

theorem idx_of_g_eq {k k' : TK} {r r' : Fin 3} {v v' : Fin 3 → A} {i : Fin 5}
    (h : valOf (pt (.g k r) v) i = valOf (pt (.g k' r') v') i) (hne : ¬ (k = k' ∧ v = v')) :
    i = aidx k k' := by
  obtain ⟨-, h'⟩ := valOf_g_eq h
  rcases h' with h1 | ⟨h1, -, h3, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
  · exact absurd h1 hne
  · subst h1; simp [aidx, h3]
  · subst h2; cases k <;> simp_all [aidx]
  · subst h1; cases k' <;> simp_all [aidx]

/-- Two distinct tuple elements share a value at one position at most. -/
theorem eq_of_two {x y : interp.Map A} (hx : IsTupS x.1 x.2) (hy : IsTupS y.1 y.2)
    {i j : Fin 5} (hij : i ≠ j) (hi : valOf x i = valOf y i) (hj : valOf x j = valOf y j) :
    x = y := by
  rcases isTup_cases hx with ⟨k, r, v, rfl, -⟩ | ⟨v, rfl, -⟩ <;>
    rcases isTup_cases hy with ⟨k', r', v', rfl, -⟩ | ⟨v', rfl, -⟩
  · obtain ⟨rfl, -⟩ := valOf_g_eq hi
    by_contra hne'
    have hne : ¬ (k = k' ∧ v = v') := fun ⟨h1, h2⟩ => hne' (by rw [h1, h2])
    exact hij ((idx_of_g_eq hi hne).trans (idx_of_g_eq hj hne).symm)
  · exact absurd hi.symm valOf_iso_g
  · exact absurd hi valOf_iso_g
  · rw [valOf_iso_iso hi]

/-- Agreement is symmetric. -/
theorem agree_symm {B : Type} [Spec.L.Structure B] (i : Fin 5) (x y : B) :
    Spec.Agree i x y ↔ Spec.Agree i y x := by
  simp only [Spec.Agree]
  exact ⟨fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩, fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩⟩

open Classical in
theorem ham_symm {B : Type} [Spec.L.Structure B] (x y : B) : Spec.ham x y = Spec.ham y x := by
  unfold Spec.ham
  congr 1
  exact Finset.filter_congr fun i _ => not_congr (agree_symm i x y)

theorem ham_le_five {B : Type} [Spec.L.Structure B] (x y : B) : Spec.ham x y ≤ 5 := by
  unfold Spec.ham
  exact (Finset.card_le_univ _).trans (by simp)

open Classical in
theorem ham_eq {B : Type} [Spec.L.Structure B] (x y : B) :
    Spec.ham x y + (Finset.univ.filter fun i : Fin 5 => Spec.Agree i x y).card = 5 := by
  unfold Spec.ham
  rw [add_comm, Finset.card_filter_add_card_filter_not]
  simp

open Classical in
theorem four_le_ham {x y : interp.Map A} (hx : IsTupS x.1 x.2) (hy : IsTupS y.1 y.2)
    (hxy : x ≠ y) : 4 ≤ Spec.ham x y := by
  have h := ham_eq x y
  have h1 : (Finset.univ.filter fun i : Fin 5 => Spec.Agree i x y).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, agree_iff hx hy] at hi hj
    by_contra hij
    exact hxy (eq_of_two hx hy hij hi hj)
  omega

open Classical in
theorem five_le_ham_iff {x y : interp.Map A} (hx : IsTupS x.1 x.2) (hy : IsTupS y.1 y.2) :
    5 ≤ Spec.ham x y ↔ ∀ i, valOf x i ≠ valOf y i := by
  have h := ham_eq x y
  constructor
  · intro h5 i hi
    have : (Finset.univ.filter fun i : Fin 5 => Spec.Agree i x y).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact this (Finset.mem_univ i) ((agree_iff hx hy i).mpr hi)
  · intro hn
    have : (Finset.univ.filter fun i : Fin 5 => Spec.Agree i x y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hi
      exact hn i ((agree_iff hx hy i).mp hi)
    rw [this, Finset.card_empty] at h
    omega

end Proof
