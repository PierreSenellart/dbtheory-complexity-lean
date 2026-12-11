import Problem

/-!
# Generic facts about the problem's definitions

Existence of cores, Boolean edit distance values, and the edit distance between a query
made of reflexive atoms and a query whose cores have no reflexive atom.
-/

namespace ProofCore

open Problem

/-- An atom is reflexive when all its arguments are equal. -/
def Refl (α : Atom) : Prop := ∀ u ∈ α.2, ∀ v ∈ α.2, u = v

theorem renameAtom_id (α : Atom) : renameAtom id α = α := by
  simp [renameAtom]

theorem renameAtom_comp (g h : ℕ → ℕ) (α : Atom) :
    renameAtom g (renameAtom h α) = renameAtom (g ∘ h) α := by
  simp [renameAtom, List.map_map]

theorem refl_rename {h : ℕ → ℕ} {α : Atom} (hα : Refl α) : Refl (renameAtom h α) := by
  intro u hu v hv
  simp only [renameAtom, List.mem_map] at hu hv
  obtain ⟨u', hu', rfl⟩ := hu
  obtain ⟨v', hv', rfl⟩ := hv
  rw [hα u' hu' v' hv']

theorem refl_of_rename_inj {h : ℕ → ℕ} (hinj : Function.Injective h) {α : Atom}
    (hα : Refl (renameAtom h α)) : Refl α := by
  intro u hu v hv
  apply hinj
  exact hα (h u) (by simp only [renameAtom]; exact List.mem_map_of_mem hu)
    (h v) (by simp only [renameAtom]; exact List.mem_map_of_mem hv)

theorem renameAtom_injective {h : ℕ → ℕ} (hinj : Function.Injective h) :
    Function.Injective (renameAtom h) := by
  intro α β hαβ
  simp only [renameAtom, Prod.mk.injEq] at hαβ
  exact Prod.ext hαβ.1 ((List.map_injective_iff.mpr hinj) hαβ.2)

/-! ## Answers of Boolean queries -/

theorem answers_iff_of_nil (q : CQ) (hq : q.answer = []) (I : Finset Atom) :
    Answers q I [] ↔ ∃ h : ℕ → ℕ, ∀ α ∈ q.body, renameAtom h α ∈ I := by
  simp [Answers, hq]

/-! ## Existence of cores -/

theorem exists_core (q : CQ) : ∃ C, IsCoreOf q C := by
  classical
  let S := (canonicalFacts q).powerset.filter
    (fun C => ∃ h, IsHom h (canonicalFacts q) q.answer C q.answer)
  have hne : S.Nonempty := by
    refine ⟨canonicalFacts q, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_powerset, subset_refl, true_and]
    exact ⟨id, fun α hα => by rwa [renameAtom_id], by simp⟩
  obtain ⟨C, hCS, hmin⟩ := S.exists_min_image Finset.card hne
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hCS
  obtain ⟨hsub, g, hg⟩ := hCS
  refine ⟨C, hsub, ?_, ⟨g, hg⟩, ⟨id, fun α hα => by rw [renameAtom_id]; exact hsub hα, by simp⟩⟩
  intro h hh v hv
  by_contra hno
  push Not at hno
  let C' := C.image (renameAtom h)
  have hC'sub : C' ⊆ C := by
    intro β hβ
    simp only [C', Finset.mem_image] at hβ
    obtain ⟨α, hα, rfl⟩ := hβ
    exact hh.1 α hα
  obtain ⟨α, hαC, hvα⟩ := hv
  have hαnot : α ∉ C' := by
    intro hα'
    simp only [C', Finset.mem_image] at hα'
    obtain ⟨β, hβ, hβα⟩ := hα'
    rw [← hβα] at hvα
    simp only [renameAtom, List.mem_map] at hvα
    obtain ⟨u, hu, huv⟩ := hvα
    exact hno u ⟨β, hβ, hu⟩ huv
  have hlt : C'.card < C.card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset hC'sub).mpr ⟨α, hαC, hαnot⟩)
  have hC'S : C' ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hC'sub.trans hsub, h ∘ g, ?_, ?_⟩
    · intro β hβ
      rw [← renameAtom_comp]
      exact Finset.mem_image_of_mem _ (hg.1 β hβ)
    · rw [← List.map_map, hg.2, hh.2]
  exact absurd (hmin C' hC'S) (not_le.mpr hlt)

/-! ## Edit distance values of Boolean queries -/

theorem mem_editDistValues_of_nil (q₁ q₂ : CQ) (h1 : q₁.answer = []) (h2 : q₂.answer = [])
    (C₁ C₂ : Finset Atom) (hc1 : IsCoreOf q₁ C₁) (hc2 : IsCoreOf q₂ C₂) :
    (symmDiff C₁ C₂).card ∈ editDistValues q₁ q₂ := by
  refine ⟨C₁, C₂, Equiv.refl ℕ, hc1, hc2, by simp [h1, h2], ?_⟩
  congr 2
  ext β
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    have : renameAtom (Equiv.refl ℕ) γ = γ := renameAtom_id γ
    rwa [this]
  · intro hβ
    exact ⟨β, hβ, renameAtom_id β⟩

theorem editDistValues_nonempty_of_nil (q₁ q₂ : CQ) (h1 : q₁.answer = [])
    (h2 : q₂.answer = []) : (editDistValues q₁ q₂).Nonempty := by
  obtain ⟨C₁, hc1⟩ := exists_core q₁
  obtain ⟨C₂, hc2⟩ := exists_core q₂
  exact ⟨_, mem_editDistValues_of_nil q₁ q₂ h1 h2 C₁ C₂ hc1 hc2⟩

theorem card_symmDiff_of_refl (C₁ C₂ : Finset Atom) (ρ : Equiv.Perm ℕ)
    (h1 : ∀ α ∈ C₁, Refl α) (h2 : ∀ β ∈ C₂, ¬ Refl β) :
    (symmDiff C₁ (C₂.image (renameAtom ρ))).card = C₁.card + C₂.card := by
  classical
  have hdisj : Disjoint C₁ (C₂.image (renameAtom ρ)) := by
    rw [Finset.disjoint_left]
    intro α hα hα'
    simp only [Finset.mem_image] at hα'
    obtain ⟨β, hβ, rfl⟩ := hα'
    exact h2 β hβ (refl_of_rename_inj ρ.injective (h1 _ hα))
  rw [hdisj.symmDiff_eq_sup, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (renameAtom_injective ρ.injective)]

/-- If every core of `q₁` has size `ℓ` and consists of reflexive atoms, and no core of `q₂`
has a reflexive atom, then the edit distance values are the `ℓ + |C₂|`. -/
theorem mem_editDistValues_refl {q₁ q₂ : CQ} {ℓ : ℕ}
    (h1 : ∀ C₁, IsCoreOf q₁ C₁ → C₁.card = ℓ ∧ ∀ α ∈ C₁, Refl α)
    (h2 : ∀ C₂, IsCoreOf q₂ C₂ → ∀ β ∈ C₂, ¬ Refl β) {m : ℕ}
    (hm : m ∈ editDistValues q₁ q₂) : ∃ C₂, IsCoreOf q₂ C₂ ∧ m = ℓ + C₂.card := by
  obtain ⟨C₁, C₂, ρ, hc1, hc2, -, rfl⟩ := hm
  refine ⟨C₂, hc2, ?_⟩
  rw [card_symmDiff_of_refl C₁ C₂ ρ (h1 C₁ hc1).2 (h2 C₂ hc2), (h1 C₁ hc1).1]

/-! ## Cores and fitting -/

/-- A core of a query, read as a Boolean query. -/
noncomputable def coreQuery (C : Finset Atom) : CQ := ⟨[], C.toList⟩

theorem answers_coreQuery {C : Finset Atom} {I : Finset Atom} :
    Answers (coreQuery C) I [] ↔ ∃ h : ℕ → ℕ, ∀ α ∈ C, renameAtom h α ∈ I := by
  simp [Answers, coreQuery]

/-- A core of a Boolean query that maps into `I` maps into `I`; and if the core maps
into `I`, so does the query. -/
theorem answers_core_iff {q : CQ} (hq : q.answer = []) {C : Finset Atom} (hC : IsCoreOf q C)
    (I : Finset Atom) : Answers (coreQuery C) I [] ↔ Answers q I [] := by
  rw [answers_coreQuery, answers_iff_of_nil q hq]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨f, hf, -⟩ := hC.2.2.1
    refine ⟨g ∘ f, fun α hα => ?_⟩
    rw [← renameAtom_comp]
    exact hg _ (hf α (by simpa [canonicalFacts] using hα))
  · rintro ⟨g, hg⟩
    refine ⟨g, fun α hα => hg α ?_⟩
    have := hC.1 hα
    simpa [canonicalFacts] using this

end ProofCore
