import Proof.OutNames

/-!
# The atoms of the CQ elements of the output, compared with the abstract query pair
-/

namespace Proof

open Problem DescriptiveComplexity FinSat FirstOrder Language

theorem AAtom.conc_map {V W : Type} (ν : W → ℕ) (σ : V → W) (β : AAtom V) :
    AAtom.conc ν (β.map σ) = AAtom.conc (ν ∘ σ) β := by
  simp only [AAtom.conc, AAtom.map, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  cases t <;> rfl

theorem conc_patA {W : Type} (ν : W → ℕ) (k r : ℕ) (u w : ATerm W) :
    AAtom.conc ν ⟨r, patA k u w⟩ = ⟨r, u.conc ν :: List.replicate k (w.conc ν)⟩ := by
  simp [AAtom.conc, patA, List.map_replicate]

section Abs

variable {A : Type} [Language.finsat.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

theorem occ_mono_iff (t : MT) (ii : Fin 5 → A) (v : RK × A) :
    Occ (mono (amin A) (els A) rnO t ii) v ↔ OccV (amin A) t ii v := by
  constructor
  · rintro ⟨_, ⟨ak, b, hb, rfl⟩, hv⟩
    simp only [mkAtom, List.mem_append, List.mem_map] at hv
    refine ⟨ak, b, hb, ?_⟩
    rcases hv with ⟨p, -, hp⟩ | hv
    · exact Or.inl ⟨p, by cases hp; rfl⟩
    · right
      cases h : aext (amin A) ak with
      | none => simp [h] at hv
      | some w => simp [h] at hv; rw [hv]
  · rintro ⟨ak, b, hb, h⟩
    refine ⟨_, ⟨ak, b, hb, rfl⟩, ?_⟩
    simp only [mkAtom, List.mem_append, List.mem_map]
    rcases h with ⟨p, hp⟩ | h
    · exact Or.inl ⟨p, mem_els p, by rw [hp]⟩
    · right; rw [h]; simp

/-- The concrete monomial atom. -/
noncomputable def mAtomC (t : MT) (ii : Fin 5 → A) (ak : AK) (b : A) : Atom :=
  AAtom.conc (νvO (t, ii)) (mkAtom (amin A) (els A) rnO t ak ii b)

theorem mem_smallSet_iff (i : SIdx (amin A)) (α : Atom) :
    α ∈ smallSet (amin A) (els A) rnO (rRO (A := A)) (rVO (A := A)) νvO i ↔
      (∃ s : Sym A, symex s ∧ α = ⟨rnO s, List.replicate (s.arity (els A).length) .venus⟩) ∨
      α = ⟨rRO (A := A), .venus :: List.replicate (els A).length .venus⟩ ∨
      α = ⟨rVO (A := A), .venus :: List.replicate (els A).length .venus⟩ ∨
      α = ⟨rRO (A := A), .venus :: List.replicate (els A).length .mars⟩ ∨
      α = ⟨rRO (A := A), .mars :: List.replicate (els A).length .venus⟩ ∨
      (∃ v, OccV (amin A) i.1.1 i.1.2 v ∧
        α = ⟨rVO (A := A), .mars :: List.replicate (els A).length (.var (νvO i.1 v))⟩) ∨
      (∃ ak b, aex (amin A) i.1.1 ak i.1.2 b ∧ α = mAtomC i.1.1 i.1.2 ak b) := by
  simp only [smallSet, smallA, goodA, goodSet, Set.mem_image, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rcases hβ with ((((⟨p, ⟨s, hs, rfl⟩, rfl⟩ | rfl | rfl) | rfl | rfl) | ⟨w, rfl⟩) | hβ)
    · exact Or.inl ⟨s, hs, by simp [AAtom.conc, List.map_replicate, ATerm.conc]⟩
    · exact Or.inr (Or.inl (by rw [conc_patA]; rfl))
    · exact Or.inr (Or.inr (Or.inl (by rw [conc_patA]; rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [conc_patA]; rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [conc_patA]; rfl)))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w.1, ?_, by rw [conc_patA]; rfl⟩)))))
      exact (occ_mono_iff _ _ _).mp w.2
    · obtain ⟨ak, b, hb, he⟩ := hβ
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ak, b, hb, ?_⟩)))))
      have : AAtom.conc (fun w : {v // Occ (mono (amin A) (els A) rnO i.1.1 i.1.2) v} =>
          νvO i.1 w.1) β = AAtom.conc (νvO i.1) (β.map Subtype.val) := by
        rw [AAtom.conc_map]; rfl
      rw [this, he]; rfl
  · rintro (⟨s, hs, rfl⟩ | rfl | rfl | rfl | rfl | ⟨v, hv, rfl⟩ | ⟨ak, b, hb, rfl⟩)
    · exact ⟨⟨rnO s, List.replicate (s.arity (els A).length) .venus⟩,
        Or.inl (Or.inl (Or.inl (Or.inl ⟨_, ⟨s, hs, rfl⟩, rfl⟩))),
        by simp [AAtom.conc, List.map_replicate, ATerm.conc]⟩
    · exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))), by rw [conc_patA]; rfl⟩
    · exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl)))), by rw [conc_patA]; rfl⟩
    · exact ⟨_, Or.inl (Or.inl (Or.inr (Or.inl rfl))), by rw [conc_patA]; rfl⟩
    · exact ⟨_, Or.inl (Or.inl (Or.inr (Or.inr rfl))), by rw [conc_patA]; rfl⟩
    · exact ⟨_, Or.inl (Or.inr ⟨⟨v, (occ_mono_iff _ _ _).mpr hv⟩, rfl⟩), by rw [conc_patA]; rfl⟩
    · let α := mkAtom (amin A) (els A) rnO i.1.1 ak i.1.2 b
      have hα : α ∈ mono (amin A) (els A) rnO i.1.1 i.1.2 := ⟨ak, b, hb, rfl⟩
      refine ⟨liftAtom _ α hα, Or.inr (liftAtom_mem _ α hα), ?_⟩
      have : AAtom.conc (fun w : {v // Occ (mono (amin A) (els A) rnO i.1.1 i.1.2) v} =>
          νvO i.1 w.1) (liftAtom _ α hα) =
          AAtom.conc (νvO i.1) ((liftAtom _ α hα).map Subtype.val) := by
        rw [AAtom.conc_map]; rfl
      rw [this, liftAtom_map]; rfl

theorem mem_bigSet_iff (α : Atom) :
    α ∈ bigSet (amin A) (els A) rnO (rRO (A := A)) (rVO (A := A)) νvO νaO ↔
      (∃ i j : BIdx (amin A), i ≠ j ∧ α = ⟨rRO (A := A),
        .var (νaO i.1) :: List.replicate (els A).length (.var (νaO j.1))⟩) ∨
      (∃ i : BIdx (amin A), α = ⟨rRO (A := A),
        .venus :: List.replicate (els A).length (.var (νaO i.1))⟩ ∨
        α = ⟨rRO (A := A), .var (νaO i.1) :: List.replicate (els A).length .venus⟩) ∨
      (∃ i : BIdx (amin A), ∃ v, OccV (amin A) i.1.1 i.1.2 v ∧ α = ⟨rVO (A := A),
        .var (νaO i.1) :: List.replicate (els A).length (.var (νvO i.1 v))⟩) ∨
      (∃ i : BIdx (amin A), ∃ ak b, aex (amin A) i.1.1 ak i.1.2 b ∧
        α = mAtomC i.1.1 i.1.2 ak b) := by
  simp only [bigSet, bigA, Set.mem_image, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rcases hβ with (((⟨i, j, hij, rfl⟩ | ⟨i, rfl | rfl⟩) | ⟨i, w, rfl⟩) | ⟨i, β, hβ, rfl⟩)
    · exact Or.inl ⟨i, j, hij, by rw [conc_patA]; rfl⟩
    · exact Or.inr (Or.inl ⟨i, Or.inl (by rw [conc_patA]; rfl)⟩)
    · exact Or.inr (Or.inl ⟨i, Or.inr (by rw [conc_patA]; rfl)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, w.1, (occ_mono_iff _ _ _).mp w.2,
        by rw [conc_patA]; rfl⟩))
    · obtain ⟨ak, b, hb, he⟩ := hβ
      refine Or.inr (Or.inr (Or.inr ⟨i, ak, b, hb, ?_⟩))
      rw [AAtom.conc_map]
      have : AAtom.conc (bigName (amin A) (els A) rnO νvO νaO ∘ fun w => Sum.inl ⟨i, w⟩) β =
          AAtom.conc (νvO i.1) (β.map Subtype.val) := by
        rw [AAtom.conc_map]; rfl
      rw [this, he]; rfl
  · rintro (⟨i, j, hij, rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, v, hv, rfl⟩ | ⟨i, ak, b, hb, rfl⟩)
    · exact ⟨_, Or.inl (Or.inl (Or.inl ⟨i, j, hij, rfl⟩)), by rw [conc_patA]; rfl⟩
    · exact ⟨_, Or.inl (Or.inl (Or.inr ⟨i, Or.inl rfl⟩)), by rw [conc_patA]; rfl⟩
    · exact ⟨_, Or.inl (Or.inl (Or.inr ⟨i, Or.inr rfl⟩)), by rw [conc_patA]; rfl⟩
    · exact ⟨_, Or.inl (Or.inr ⟨i, ⟨v, (occ_mono_iff _ _ _).mpr hv⟩, rfl⟩),
        by rw [conc_patA]; rfl⟩
    · let α := mkAtom (amin A) (els A) rnO i.1.1 ak i.1.2 b
      have hα : α ∈ mono (amin A) (els A) rnO i.1.1 i.1.2 := ⟨ak, b, hb, rfl⟩
      refine ⟨(liftAtom _ α hα).map fun w => Sum.inl ⟨i, w⟩,
        Or.inr ⟨i, _, liftAtom_mem _ α hα, rfl⟩, ?_⟩
      rw [AAtom.conc_map]
      have : AAtom.conc (bigName (amin A) (els A) rnO νvO νaO ∘ fun w => Sum.inl ⟨i, w⟩)
          (liftAtom _ α hα) = AAtom.conc (νvO i.1) ((liftAtom _ α hα).map Subtype.val) := by
        rw [AAtom.conc_map]; rfl
      rw [this, liftAtom_map]; rfl

end Abs

end Proof
