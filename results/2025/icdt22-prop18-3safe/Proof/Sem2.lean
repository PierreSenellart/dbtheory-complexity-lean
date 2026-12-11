import Proof.Sem

/-!
# Databases satisfying the check are extensions of the instance
-/

namespace Proof

open Problem FirstOrder FirstOrder.Language DescriptiveComplexity

variable {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {B : SOBlock} (φ : (Lst L B).Sentence)
variable {A : Type} [L.Structure A] [LinearOrder A] [Fintype A]

/-- The extended structure with an assignment of the block. -/
@[reducible] def extSt (A : Type) [L.Structure A] (m : ℕ) (ρ : B.Assignment (A ⊕ Fin m)) :
    (Lst L B).Structure (A ⊕ Fin m) :=
  @sumStructure (newLang L) B.lang (A ⊕ Fin m) (extStructure L A m) (B.structure ρ)

theorem forall₂_finRange_ofFn {β : Type} {l : ℕ} {R : Fin l → β → Prop} (f : Fin l → β) :
    List.Forall₂ R (List.finRange l) (List.ofFn f) ↔ ∀ i, R i (f i) := by
  rw [List.forall₂_iff_get]
  simp only [List.length_finRange, List.length_ofFn, List.get_eq_getElem, List.getElem_finRange,
    List.getElem_ofFn, true_and]
  constructor
  · intro h i; exact h i i.2 i.2
  · intro h i h1 _; exact h ⟨i, h1⟩

theorem forall₂_finRange_eq {l : ℕ} (g : Fin l → ℕ) (t : List ℕ) :
    List.Forall₂ (fun i v => v = g i) (List.finRange l) t ↔ t = List.ofFn g := by
  constructor
  · intro h
    have hl := h.length_eq
    simp only [List.length_finRange] at hl
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    rw [List.forall₂_iff_get] at h
    have := h.2 i (by simp; omega) h1
    simpa using this
  · rintro rfl
    exact (forall₂_finRange_ofFn g).mpr fun _ => rfl

section Hyp

variable {D : ℕ → Set Tuple} {m : ℕ} (ρ : B.Assignment (A ⊕ Fin m))

theorem nameRel_iff (hc : Cons φ A D) (e : A ⊕ Fin m ≃ Dom D)
    (e1 : ∀ a, NameRel φ D a (e (Sum.inl a)).1) (a : A) (x : Dom D) :
    NameRel φ D a x.1 ↔ e.symm x = Sum.inl a := by
  rw [Equiv.symm_apply_eq]
  constructor
  · intro h; exact Subtype.ext (hc.single a _ _ h (e1 a))
  · rintro rfl; exact e1 a

theorem hyp_ok (hD : IsDatabase (schemaA φ A) D) (hc : Cons φ A D) (e : A ⊕ Fin m ≃ Dom D)
    (e1 : ∀ a, NameRel φ D a (e (Sum.inl a)).1) (e2 : ∀ i, [(e (Sum.inr i)).1] ∉ D 1)
    (eρ : ∀ i, (⟨B.arity i, Sum.inr ⟨i, rfl⟩⟩ : Σ l, (Lst L B).Relations l) ∈ syms φ →
      ∀ z, ρ i z ↔ vals (e ∘ z) ∈ D (nm φ (Sum.inr ⟨i, rfl⟩ : (Lst L B).Relations (B.arity i)))) :
    ∀ l (R : (Lst L B).Relations l), ⟨l, R⟩ ∈ symsOf φ →
      (∀ t ∈ D (nm φ R), t.length = l) ∧
      ∀ xs : Fin l → Dom D, vals xs ∈ D (nm φ R) ↔
        @Structure.RelMap (Lst L B) (Dom D) (@Equiv.inducedStructure _ _ _ (extSt A m ρ) e) l R xs := by
  intro l R hR
  have hRs : (⟨l, R⟩ : Σ l, (Lst L B).Relations l) ∈ syms φ := hR
  rcases R with (r | o) | ⟨i, hi⟩
  · -- a symbol of the base vocabulary
    have hj := symIdx_lt φ hRs
    have hsj := getElem_symIdx φ hRs
    refine ⟨db_len hD ?_, fun xs => ?_⟩
    · show (schemaA φ A)[2 + symIdx φ _]? = some l
      rw [schemaA_sym φ A _ hj, hsj]
    have hrel := hc.rel _ hj
    rw [hsj] at hrel
    show vals xs ∈ D (2 + symIdx φ _) ↔ ∃ y, (∀ i, e.symm (xs i) = Sum.inl (y i)) ∧ Structure.RelMap r y
    rw [hrel, vals]
    simp only [forall₂_finRange_ofFn, nameRel_iff φ hc e e1]
    constructor
    · rintro ⟨ā, hr, h⟩; exact ⟨ā, h, hr⟩
    · rintro ⟨ā, h, hr⟩; exact ⟨ā, hr, h⟩
  · -- the mark of the original elements
    cases o
    refine ⟨db_len hD (schemaA_one φ A), fun xs => ?_⟩
    show [(xs 0).1] ∈ D 1 ↔ IsOld (e.symm (xs 0))
    rcases h : e.symm (xs 0) with a | i
    · rw [Equiv.symm_apply_eq] at h
      rw [h]
      exact iff_of_true (hc.inOld a _ (e1 a)) trivial
    · rw [Equiv.symm_apply_eq] at h
      rw [h]
      exact iff_of_false (e2 i) id
  · -- a relation variable of the block
    subst hi
    have hj := symIdx_lt φ hRs
    have hsj := getElem_symIdx φ hRs
    refine ⟨db_len hD ?_, fun xs => ?_⟩
    · show (schemaA φ A)[2 + symIdx φ _]? = some (B.arity i)
      rw [schemaA_sym φ A _ hj, hsj]
    have := eρ i hRs (e.symm ∘ xs)
    rw [show e ∘ e.symm ∘ xs = xs by funext; simp] at this
    exact this.symm

theorem trans_iff (hD : IsDatabase (schemaA φ A) D) (hc : Cons φ A D) (e : A ⊕ Fin m ≃ Dom D)
    (e1 : ∀ a, NameRel φ D a (e (Sum.inl a)).1) (e2 : ∀ i, [(e (Sum.inr i)).1] ∉ D 1)
    (eρ : ∀ i, (⟨B.arity i, Sum.inr ⟨i, rfl⟩⟩ : Σ l, (Lst L B).Relations l) ∈ syms φ →
      ∀ z, ρ i z ↔ vals (e ∘ z) ∈ D (nm φ (Sum.inr ⟨i, rfl⟩ : (Lst L B).Relations (B.arity i))))
    (lam : ℕ → Set Tuple) (t : Tuple) :
    t ∈ eval lam D (trans (nm φ) φ) ↔
      t = [] ∧ @Sentence.Realize (Lst L B) (A ⊕ Fin m) (extSt A m ρ) φ := by
  let _ : (Lst L B).Structure (A ⊕ Fin m) := extSt A m ρ
  let _ : (Lst L B).Structure (Dom D) := e.inducedStructure
  have h0 : ∀ t ∈ D 0, ∃ v, t = [v] := by
    intro t ht
    have := db_len hD (schemaA_zero φ A) t ht
    match t, this with
    | [v], _ => exact ⟨v, rfl⟩
  rw [mem_eval_trans (nm φ) lam h0 φ (hyp_ok φ ρ hD hc e e1 e2 eρ)]
  have hiso : (A ⊕ Fin m) ≃[Lst L B] Dom D := e.inducedStructureEquiv
  rw [StrongHomClass.realize_sentence hiso φ]
  have hE : (Empty.elim : Empty → Dom D) = default := Subsingleton.elim _ _
  constructor
  · rintro ⟨xs, rfl, h⟩
    refine ⟨by simp [vals], ?_⟩
    have : xs = default := Subsingleton.elim _ _
    subst this
    rw [hE] at h
    exact h
  · rintro ⟨rfl, h⟩
    refine ⟨default, by simp [vals], ?_⟩
    rw [hE]
    exact h

end Hyp

end Proof
