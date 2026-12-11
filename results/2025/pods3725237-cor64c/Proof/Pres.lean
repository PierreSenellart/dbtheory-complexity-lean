import Spec

/-!
# Reading a structure in the order of its linear order

Generic lemmas on `Spec.parse (Spec.presOf ord)` for a finite `crpqMin`
structure whose relation `lt` is a strict linear order.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

namespace PP

section Order

variable {M : Type} [Language.crpqMin.Structure M] [Fintype M]

open Classical in
/-- The rank of an element in the order `lt`. -/
noncomputable def idx (x : M) : ℕ := (Finset.univ.filter (fun y => CMLt y x)).card

theorem idx_lt_of (hw : WFOrder M) {x y : M} (h : CMLt x y) : idx x < idx y := by
  classical
  unfold idx
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hw.2.1 _ _ _ hz h
  · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hw.1 x this

theorem idx_lt_iff (hw : WFOrder M) (x y : M) : CMLt x y ↔ idx x < idx y := by
  refine ⟨idx_lt_of hw, fun h => ?_⟩
  rcases hw.2.2 x y with h' | h' | h'
  · exact h'
  · subst h'; exact absurd h (lt_irrefl _)
  · exact absurd (idx_lt_of hw h') (by omega)

theorem idx_injective (hw : WFOrder M) : Function.Injective (idx (M := M)) := by
  intro x y h
  rcases hw.2.2 x y with h' | h' | h'
  · have := idx_lt_of hw h'; omega
  · exact h'
  · have := idx_lt_of hw h'; omega

theorem idx_lt_card (hw : WFOrder M) (x : M) : idx x < Fintype.card M := by
  classical
  unfold idx
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  refine ⟨Finset.subset_univ _, fun h => ?_⟩
  have := h (Finset.mem_univ x)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact hw.1 x this

/-- The numbering of the elements in the order `lt`. -/
noncomputable def ordE (hw : WFOrder M) : M ≃ Fin (Fintype.card M) :=
  Equiv.ofBijective (fun x => ⟨idx x, idx_lt_card hw x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y h => idx_injective hw (congrArg Fin.val h), by simp⟩)

theorem isOrd_ordE (hw : WFOrder M) : IsOrd (ordE hw) := fun x y => by
  rw [idx_lt_iff hw, Fin.lt_def]; rfl

end Order

section Pres

variable (S : FinPresentation Language.crpqMin)

theorem mem_elems (p : Fin S.card → Bool) (i : Fin S.card) : i ∈ elems S p ↔ p i = true := by
  simp [elems]

theorem elems_nodup (p : Fin S.card → Bool) : (elems S p).Nodup :=
  (List.nodup_finRange _).filter _

theorem elems_eq_nil (p : Fin S.card → Bool) (h : ∀ j, p j = false) : elems S p = [] := by
  simp [elems, h]

theorem elems_eq_singleton (p : Fin S.card → Bool) (i : Fin S.card) (h : ∀ j, p j = true ↔ j = i) :
    elems S p = [i] := by
  have hn := elems_nodup S p
  have hmem : ∀ j, j ∈ elems S p ↔ j = i := fun j => (mem_elems S p j).trans (h j)
  have hlen : (elems S p).length = 1 := by
    rw [← List.toFinset_card_of_nodup hn]
    have : (elems S p).toFinset = {i} := by ext j; simp [hmem]
    simp [this]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  have : a = i := (hmem a).mp (by simp [ha])
  rw [ha, this]

theorem length_elems (p : Fin S.card → Bool) :
    (elems S p).length = (Finset.univ.filter (fun j => p j = true)).card := by
  rw [← List.toFinset_card_of_nodup (elems_nodup S p)]
  congr 1
  ext j; simp [mem_elems]

theorem find?_eq {α : Type} (p : α → Bool) (y : α) (h : ∀ z, p z = true ↔ z = y) :
    ∀ l : List α, y ∈ l → l.find? p = some y
  | [], hy => absurd hy (List.not_mem_nil)
  | a :: l, hy => by
    by_cases ha : p a = true
    · rw [List.find?_cons_of_pos ha, (h a).mp ha]
    · rw [List.find?_cons_of_neg ha]
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd ((h _).mpr rfl) ha
      · exact find?_eq p y h l hy'

theorem target_eq (R : Language.crpqMin.Relations 2) (x y : Fin S.card)
    (h : ∀ z, B S R x z = true ↔ z = y) : target S R x = y.val := by
  unfold target
  rw [find?_eq _ y h _ (List.mem_finRange y)]
  rfl

theorem letterOf_eq (o ℓ : Fin S.card) (h : ∀ z, B S cmLab o z = true ↔ z = ℓ) :
    letterOf S o = (elems S fun z => U S cmLetter z && decide (z < ℓ)).length := by
  unfold letterOf
  rw [find?_eq _ ℓ h _ (List.mem_finRange ℓ)]

end Pres

section PresOf

variable {M : Type} [Language.crpqMin.Structure M] {m : ℕ} (ord : M ≃ Fin m)

theorem U_presOf (R : Language.crpqMin.Relations 1) (i : Fin (presOf ord).card) :
    U (presOf ord) R i = true ↔ RelMap R ![ord.symm i] := by
  simp only [U, presOf, decide_eq_true_eq]
  exact Iff.of_eq (congrArg (RelMap R) (funext fun j => by fin_cases j; rfl))

theorem B_presOf (R : Language.crpqMin.Relations 2) (i j : Fin (presOf ord).card) :
    B (presOf ord) R i j = true ↔ RelMap R ![ord.symm i, ord.symm j] := by
  simp only [B, presOf, decide_eq_true_eq]
  exact Iff.of_eq (congrArg (RelMap R) (funext fun k => by fin_cases k <;> rfl))

theorem card_presOf : (presOf ord).card = m := rfl

end PresOf

end PP

namespace PP

section Rank

variable (S : FinPresentation Language.crpqMin)

/-- The rank of a letter among the letters. -/
def rkS (ℓ : Fin S.card) : ℕ := (elems S fun z => U S cmLetter z && decide (z < ℓ)).length

theorem rkS_lt (ℓ : Fin S.card) (h : U S cmLetter ℓ = true) : rkS S ℓ < numLetters S := by
  unfold rkS numLetters
  rw [length_elems, length_elems]
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hz ⊢
    exact hz.1
  · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, h⟩)
    simp at this

theorem rkS_lt_of_lt {ℓ₁ ℓ₂ : Fin S.card} (h₁ : U S cmLetter ℓ₁ = true) (h : ℓ₁ < ℓ₂) :
    rkS S ℓ₁ < rkS S ℓ₂ := by
  unfold rkS
  rw [length_elems, length_elems]
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 h⟩
  · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ₁, by simp [h₁, h]⟩)
    simp at this

theorem rkS_injective {ℓ₁ ℓ₂ : Fin S.card} (h₁ : U S cmLetter ℓ₁ = true)
    (h₂ : U S cmLetter ℓ₂ = true) (h : rkS S ℓ₁ = rkS S ℓ₂) : ℓ₁ = ℓ₂ := by
  rcases lt_trichotomy ℓ₁ ℓ₂ with h' | h' | h'
  · have := rkS_lt_of_lt S h₁ h'; omega
  · exact h'
  · have := rkS_lt_of_lt S h₂ h'; omega

end Rank

end PP
