import Problem

/-!
# Generic facts about homomorphisms, cores and renamings
-/

namespace Problem

theorem mem_adom {I : Finset Atom} {v : ℕ} : v ∈ adom I ↔ ∃ f ∈ I, v ∈ f.2 := by
  simp [adom]

theorem mem_mapFacts {h : ℕ → ℕ} {I : Finset Atom} {g : Atom} :
    g ∈ mapFacts h I ↔ ∃ f ∈ I, (f.1, f.2.map h) = g := by
  simp [mapFacts]

theorem mapFacts_mapFacts (g h : ℕ → ℕ) (I : Finset Atom) :
    mapFacts g (mapFacts h I) = mapFacts (g ∘ h) I := by
  ext f
  simp only [mem_mapFacts]
  constructor
  · rintro ⟨_, ⟨f', hf', rfl⟩, rfl⟩
    exact ⟨f', hf', by simp [List.map_map]⟩
  · rintro ⟨f', hf', rfl⟩
    exact ⟨_, ⟨f', hf', rfl⟩, by simp [List.map_map]⟩

theorem mapFacts_id (I : Finset Atom) : mapFacts id I = I := by
  ext f
  simp [mem_mapFacts]

theorem mapFacts_congr {g h : ℕ → ℕ} {I : Finset Atom} (hgh : ∀ v ∈ adom I, g v = h v) :
    mapFacts g I = mapFacts h I := by
  ext f
  simp only [mem_mapFacts]
  constructor
  · rintro ⟨f', hf', rfl⟩
    refine ⟨f', hf', ?_⟩
    simp only [Prod.mk.injEq, true_and]
    exact List.map_congr_left fun v hv => (hgh v (mem_adom.2 ⟨f', hf', hv⟩)).symm
  · rintro ⟨f', hf', rfl⟩
    refine ⟨f', hf', ?_⟩
    simp only [Prod.mk.injEq, true_and]
    exact List.map_congr_left fun v hv => hgh v (mem_adom.2 ⟨f', hf', hv⟩)

theorem adom_mapFacts (h : ℕ → ℕ) (I : Finset Atom) :
    adom (mapFacts h I) = (adom I).image h := by
  ext v
  simp only [mem_adom, mem_mapFacts, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, hv⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact ⟨u, ⟨f, hf, hu⟩, rfl⟩
  · rintro ⟨u, ⟨f, hf, hu⟩, rfl⟩
    exact ⟨_, ⟨f, hf, rfl⟩, List.mem_map_of_mem hu⟩

theorem mapFacts_subset {h : ℕ → ℕ} {I J : Finset Atom} (hIJ : I ⊆ J) :
    mapFacts h I ⊆ mapFacts h J := Finset.image_subset_image hIJ

theorem mapFacts_card_le (h : ℕ → ℕ) (I : Finset Atom) : (mapFacts h I).card ≤ I.card :=
  Finset.card_image_le

/-! ### Homomorphisms -/

theorem IsHom.comp {I J K : Finset Atom} {a b c : List ℕ} {g h : ℕ → ℕ}
    (hg : IsHom I a J b g) (hh : IsHom J b K c h) : IsHom I a K c (h ∘ g) := by
  refine ⟨fun f hf => ?_, ?_⟩
  · have := hh.1 _ (hg.1 f hf)
    simpa [List.map_map] using this
  · rw [← List.map_map, hg.2, hh.2]

theorem HomTo.trans {I J K : Finset Atom} {a b c : List ℕ} (h₁ : HomTo I a J b)
    (h₂ : HomTo J b K c) : HomTo I a K c := by
  obtain ⟨g, hg⟩ := h₁
  obtain ⟨h, hh⟩ := h₂
  exact ⟨_, hg.comp hh⟩

theorem isHom_id_of_subset {I J : Finset Atom} (a : List ℕ) (h : I ⊆ J) : IsHom I a J a id :=
  ⟨fun f hf => by simpa using h hf, by simp⟩

theorem homTo_of_subset {I J : Finset Atom} (a : List ℕ) (h : I ⊆ J) : HomTo I a J a :=
  ⟨id, isHom_id_of_subset a h⟩

theorem HomTo.mono_left {I I' J : Finset Atom} {a b : List ℕ} (hI : I' ⊆ I)
    (h : HomTo I a J b) : HomTo I' a J b :=
  (homTo_of_subset a hI).trans h

theorem isHom_mapFacts (h : ℕ → ℕ) (I : Finset Atom) (a : List ℕ) :
    IsHom I a (mapFacts h I) (a.map h) h :=
  ⟨fun f hf => mem_mapFacts.2 ⟨f, hf, rfl⟩, rfl⟩

theorem IsHom.mapFacts_subset {I J : Finset Atom} {a b : List ℕ} {h : ℕ → ℕ}
    (hh : IsHom I a J b h) : mapFacts h I ⊆ J := by
  intro g hg
  obtain ⟨f, hf, rfl⟩ := mem_mapFacts.1 hg
  exact hh.1 f hf

/-- Homomorphisms only depend on their values on the active domain and the tuple. -/
theorem IsHom.congr {I J : Finset Atom} {a b : List ℕ} {g h : ℕ → ℕ}
    (hg : IsHom I a J b g) (hgh : ∀ v, (v ∈ adom I ∨ v ∈ a) → g v = h v) : IsHom I a J b h := by
  refine ⟨fun f hf => ?_, ?_⟩
  · have := hg.1 f hf
    rwa [List.map_congr_left fun v hv => hgh v (.inl (mem_adom.2 ⟨f, hf, hv⟩))] at this
  · rw [← hg.2]
    exact (List.map_congr_left fun v hv => hgh v (.inr hv)).symm

/-! ### Renaming by permutations -/

section Perm

variable (σ : Equiv.Perm ℕ)

theorem mapFacts_symm_mapFacts (I : Finset Atom) :
    mapFacts σ.symm (mapFacts σ I) = I := by
  rw [mapFacts_mapFacts]
  convert mapFacts_id I
  funext v
  simp

theorem mapFacts_mapFacts_symm (I : Finset Atom) :
    mapFacts σ (mapFacts σ.symm I) = I := by
  simpa using mapFacts_symm_mapFacts σ.symm I

theorem map_symm_map (a : List ℕ) : (a.map σ).map σ.symm = a := by
  simp [List.map_map]

theorem homTo_mapFacts_left_iff {I J : Finset Atom} {a b : List ℕ} :
    HomTo (mapFacts σ I) (a.map σ) J b ↔ HomTo I a J b := by
  constructor
  · intro h
    exact HomTo.trans ⟨σ, isHom_mapFacts σ I a⟩ h
  · intro h
    refine HomTo.trans ?_ h
    have := isHom_mapFacts σ.symm (mapFacts σ I) (a.map σ)
    rw [mapFacts_symm_mapFacts, map_symm_map] at this
    exact ⟨_, this⟩

theorem homTo_mapFacts_right_iff {I J : Finset Atom} {a b : List ℕ} :
    HomTo I a (mapFacts σ J) (b.map σ) ↔ HomTo I a J b := by
  constructor
  · intro h
    refine h.trans ?_
    have := isHom_mapFacts σ.symm (mapFacts σ J) (b.map σ)
    rw [mapFacts_symm_mapFacts, map_symm_map] at this
    exact ⟨_, this⟩
  · intro h
    exact h.trans ⟨σ, isHom_mapFacts σ J b⟩

theorem isCore_mapFacts_of {I : Finset Atom} {a : List ℕ} (hI : IsCore I a) :
    IsCore (mapFacts σ I) (a.map σ) := by
  intro h hh v hv
  have h' : IsHom I a I a (σ.symm ∘ h ∘ σ) := by
    have h1 := isHom_mapFacts σ I a
    have h2 := isHom_mapFacts σ.symm (mapFacts σ I) (a.map σ)
    rw [mapFacts_symm_mapFacts, map_symm_map] at h2
    exact (h1.comp hh).comp h2
  rw [adom_mapFacts] at hv ⊢
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨u, hu, hhu⟩ := hI _ h' w hw
  refine ⟨σ u, Finset.mem_image_of_mem _ hu, ?_⟩
  simp only [Function.comp_apply] at hhu
  rw [← hhu]
  simp

theorem isCore_mapFacts_iff {I : Finset Atom} {a : List ℕ} :
    IsCore (mapFacts σ I) (a.map σ) ↔ IsCore I a := by
  refine ⟨fun h => ?_, isCore_mapFacts_of σ⟩
  have := isCore_mapFacts_of σ.symm h
  rwa [mapFacts_symm_mapFacts, map_symm_map] at this

theorem isCoreOf_mapFacts_iff {C I : Finset Atom} {a : List ℕ} :
    IsCoreOf (mapFacts σ C) (mapFacts σ I) (a.map σ) ↔ IsCoreOf C I a := by
  unfold IsCoreOf
  rw [isCore_mapFacts_iff, homTo_mapFacts_left_iff, homTo_mapFacts_right_iff,
    homTo_mapFacts_left_iff, homTo_mapFacts_right_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h2, h3, h4⟩
    have := mapFacts_subset (h := σ.symm) h1
    rwa [mapFacts_symm_mapFacts, mapFacts_symm_mapFacts] at this
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨mapFacts_subset h1, h2, h3, h4⟩

theorem card_mapFacts_perm (I : Finset Atom) : (mapFacts σ I).card = I.card := by
  apply Finset.card_image_of_injective
  intro f g hfg
  simp only [Prod.mk.injEq] at hfg
  exact Prod.ext hfg.1 (List.map_injective_iff.2 σ.injective hfg.2)

theorem mapFacts_symmDiff (I J : Finset Atom) :
    mapFacts σ (symmDiff I J) = symmDiff (mapFacts σ I) (mapFacts σ J) := by
  have hinj : Function.Injective fun f : Atom => (f.1, f.2.map σ) := by
    intro f g hfg
    simp only [Prod.mk.injEq] at hfg
    exact Prod.ext hfg.1 (List.map_injective_iff.2 σ.injective hfg.2)
  exact Finset.image_symmDiff _ _ hinj

end Perm

/-- Two duplicate-free lists of the same length are related by a permutation of `ℕ`. -/
theorem exists_perm_map {l₁ l₂ : List ℕ} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hl : l₁.length = l₂.length) : ∃ σ : Equiv.Perm ℕ, l₁.map σ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact ⟨1, rfl⟩
    | cons _ _ => simp at hl
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hl
    | cons b l₂ =>
      rw [List.nodup_cons] at h₁ h₂
      obtain ⟨σ, hσ⟩ := ih h₁.2 h₂.2 (by simpa using hl)
      refine ⟨Equiv.swap b (σ a) * σ, ?_⟩
      simp only [List.map_cons, Equiv.Perm.mul_apply, Equiv.swap_apply_right, List.cons.injEq,
        true_and]
      rw [← hσ]
      refine List.map_congr_left fun x hx => ?_
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        apply h₂.1
        rw [← hσ, ← h]
        exact List.mem_map_of_mem hx
      · intro h
        exact h₁.1 (σ.injective h ▸ hx)

/-! ### Existence of cores -/

theorem exists_isCoreOf (I : Finset Atom) (a : List ℕ) : ∃ C, IsCoreOf C I a := by
  classical
  let P := I.powerset.filter fun C => HomTo I a C a
  have hIP : I ∈ P := Finset.mem_filter.2 ⟨Finset.mem_powerset_self I, homTo_of_subset a le_rfl⟩
  obtain ⟨C, hCP, hmin⟩ := P.exists_min_image Finset.card ⟨I, hIP⟩
  obtain ⟨hCI, hIC⟩ := Finset.mem_filter.1 hCP
  rw [Finset.mem_powerset] at hCI
  refine ⟨C, hCI, ?_, hIC, homTo_of_subset a hCI⟩
  intro h hh v hv
  by_contra hne
  push Not at hne
  have hsub : mapFacts h C ⊆ C := hh.mapFacts_subset
  have hmem : mapFacts h C ∈ P := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hsub.trans hCI), ?_⟩
    have := isHom_mapFacts h C a
    rw [hh.2] at this
    exact hIC.trans ⟨h, this⟩
  have hcard := hmin _ hmem
  have heq : mapFacts h C = C := Finset.eq_of_subset_of_card_le hsub hcard
  rw [← heq, adom_mapFacts] at hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
  exact hne u hu rfl

/-! ### Rigid instances -/

/-- A rigid example: every endomorphism is the identity on the active domain. -/
def Rigid (I : Finset Atom) (a : List ℕ) : Prop :=
  ∀ h : ℕ → ℕ, IsHom I a I a h → ∀ v ∈ adom I, h v = v

theorem Rigid.isCore {I : Finset Atom} {a : List ℕ} (hI : Rigid I a) : IsCore I a :=
  fun h hh v hv => ⟨v, hv, hI h hh v hv⟩

theorem Rigid.isCoreOf_self {I : Finset Atom} {a : List ℕ} (hI : Rigid I a) : IsCoreOf I I a :=
  ⟨le_rfl, hI.isCore, homTo_of_subset a le_rfl, homTo_of_subset a le_rfl⟩

theorem Rigid.eq_of_isCoreOf {C I : Finset Atom} {a : List ℕ} (hI : Rigid I a)
    (hC : IsCoreOf C I a) : C = I := by
  obtain ⟨hCI, -, ⟨g, hg⟩, -⟩ := hC
  have hg' : IsHom I a I a g := ⟨fun f hf => hCI (hg.1 f hf), hg.2⟩
  refine le_antisymm hCI fun f hf => ?_
  have := hg.1 f hf
  rwa [List.map_congr_left (g := id) fun v hv => hI g hg' v (mem_adom.2 ⟨f, hf, hv⟩),
    List.map_id] at this

end Problem
