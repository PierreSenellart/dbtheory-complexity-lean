import Problem

/-!
# General facts about CQs, homomorphisms and cores

Semantic lemmas used both by the upper bound and by the hardness proof.
-/

namespace Problem

open Finset

/-! ## Renaming atoms -/

@[simp] theorem renameAtom_fst (h : ℕ → ℕ) (α : Atom) : (renameAtom h α).1 = α.1 := rfl
@[simp] theorem renameAtom_snd (h : ℕ → ℕ) (α : Atom) : (renameAtom h α).2 = α.2.map h := rfl

theorem renameAtom_renameAtom (g h : ℕ → ℕ) (α : Atom) :
    renameAtom g (renameAtom h α) = renameAtom (g ∘ h) α := by
  simp [renameAtom, List.map_map]

@[simp] theorem renameAtom_id (α : Atom) : renameAtom id α = α := by
  simp [renameAtom]

theorem renameAtom_congr {g h : ℕ → ℕ} {α : Atom} (H : ∀ v ∈ α.2, g v = h v) :
    renameAtom g α = renameAtom h α := by
  simp only [renameAtom, Prod.mk.injEq, true_and]
  exact List.map_congr_left H

theorem renameAtom_injective {σ : ℕ → ℕ} (hσ : Function.Injective σ) :
    Function.Injective (renameAtom σ) := by
  intro α β h
  simp only [renameAtom, Prod.mk.injEq] at h
  exact Prod.ext h.1 (List.map_injective_iff.mpr hσ h.2)

theorem renameAtom_perm_symm (σ : Equiv.Perm ℕ) (α : Atom) :
    renameAtom σ.symm (renameAtom σ α) = α := by
  rw [renameAtom_renameAtom]
  have : (⇑σ.symm ∘ ⇑σ) = id := by ext; simp
  rw [this, renameAtom_id]

theorem renameAtom_perm_symm' (σ : Equiv.Perm ℕ) (α : Atom) :
    renameAtom σ (renameAtom σ.symm α) = α := by
  rw [renameAtom_renameAtom]
  have : (⇑σ ∘ ⇑σ.symm) = id := by ext; simp
  rw [this, renameAtom_id]

/-! ## Active domain -/

theorem mem_adom {I : Finset Atom} {v : ℕ} : v ∈ adom I ↔ ∃ α ∈ I, v ∈ α.2 := Iff.rfl

theorem adom_mono {I J : Finset Atom} (h : I ⊆ J) : adom I ⊆ adom J := by
  rintro v ⟨α, hα, hv⟩
  exact ⟨α, h hα, hv⟩

theorem mem_adom_image {I : Finset Atom} {g : ℕ → ℕ} {w : ℕ} :
    w ∈ adom (I.image (renameAtom g)) ↔ ∃ v ∈ adom I, g v = w := by
  constructor
  · rintro ⟨β, hβ, hw⟩
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
    simp only [renameAtom_snd, List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v, ⟨α, hα, hv⟩, rfl⟩
  · rintro ⟨v, ⟨α, hα, hv⟩, rfl⟩
    exact ⟨renameAtom g α, Finset.mem_image_of_mem _ hα, by simpa using ⟨v, hv, rfl⟩⟩

/-! ## Homomorphisms -/

theorem IsHom.comp {h g : ℕ → ℕ} {I J K : Finset Atom} {a b c : List ℕ}
    (h1 : IsHom h I a J b) (h2 : IsHom g J b K c) : IsHom (g ∘ h) I a K c := by
  refine ⟨fun α hα => ?_, ?_⟩
  · rw [← renameAtom_renameAtom]
    exact h2.1 _ (h1.1 _ hα)
  · rw [← List.map_map, h1.2, h2.2]

theorem IsHom.id_of_subset {I J : Finset Atom} {a : List ℕ} (hIJ : I ⊆ J) : IsHom id I a J a :=
  ⟨fun α hα => by simpa using hIJ hα, by simp⟩

theorem IsHom.congr {h g : ℕ → ℕ} {I J : Finset Atom} {a b : List ℕ}
    (H : ∀ v, (v ∈ adom I ∨ v ∈ a) → h v = g v) (hh : IsHom h I a J b) : IsHom g I a J b := by
  refine ⟨fun α hα => ?_, ?_⟩
  · rw [← renameAtom_congr (fun v hv => H v (Or.inl ⟨α, hα, hv⟩))]
    exact hh.1 α hα
  · rw [← hh.2]
    exact (List.map_congr_left fun v hv => H v (Or.inr hv)).symm

theorem IsHom.mono_left {h : ℕ → ℕ} {I I' J : Finset Atom} {a b : List ℕ} (hI : I' ⊆ I)
    (hh : IsHom h I a J b) : IsHom h I' a J b :=
  ⟨fun α hα => hh.1 α (hI hα), hh.2⟩

theorem IsHom.mono_right {h : ℕ → ℕ} {I J J' : Finset Atom} {a b : List ℕ} (hJ : J ⊆ J')
    (hh : IsHom h I a J b) : IsHom h I a J' b :=
  ⟨fun α hα => hJ (hh.1 α hα), hh.2⟩

theorem IsHom.image_subset {h : ℕ → ℕ} {I J : Finset Atom} {a b : List ℕ}
    (hh : IsHom h I a J b) : I.image (renameAtom h) ⊆ J := by
  intro β hβ
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
  exact hh.1 α hα

/-- A homomorphism maps the active domain into the active domain. -/
theorem IsHom.mem_adom {h : ℕ → ℕ} {I J : Finset Atom} {a b : List ℕ}
    (hh : IsHom h I a J b) {v : ℕ} (hv : v ∈ adom I) : h v ∈ adom J := by
  obtain ⟨α, hα, hvα⟩ := hv
  exact ⟨renameAtom h α, hh.1 α hα, by simpa using ⟨v, hvα, rfl⟩⟩

theorem answers_iff_isHom (q : CQ) (I : Finset Atom) (a : List ℕ) :
    Answers q I a ↔ ∃ h, IsHom h (canonicalFacts q) q.answer I a := by
  simp [Answers, IsHom, canonicalFacts]

theorem Answers.of_isHom {q : CQ} {I J : Finset Atom} {a b : List ℕ} {h : ℕ → ℕ}
    (hq : Answers q I a) (hh : IsHom h I a J b) : Answers q J b := by
  rw [answers_iff_isHom] at hq ⊢
  obtain ⟨g, hg⟩ := hq
  exact ⟨h ∘ g, hg.comp hh⟩

theorem answers_canonical (q : CQ) : Answers q (canonicalFacts q) q.answer :=
  (answers_iff_isHom _ _ _).mpr ⟨id, IsHom.id_of_subset subset_rfl⟩

/-- Chandra–Merlin: containment is witnessed by a homomorphism of canonical examples. -/
theorem contained_iff (q₁ q₂ : CQ) :
    Contained q₁ q₂ ↔
      ∃ h, IsHom h (canonicalFacts q₂) q₂.answer (canonicalFacts q₁) q₁.answer := by
  constructor
  · intro hc
    exact (answers_iff_isHom _ _ _).mp (hc _ _ (answers_canonical q₁))
  · rintro ⟨h, hh⟩ I a ha
    obtain ⟨g, hg⟩ := (answers_iff_isHom _ _ _).mp ha
    exact (answers_iff_isHom _ _ _).mpr ⟨g ∘ h, hh.comp hg⟩

/-! ## Homomorphic equivalence of CQs -/

/-- Two CQs are homomorphically equivalent (as canonical examples). -/
def HomEquiv (q p : CQ) : Prop :=
  (∃ h, IsHom h (canonicalFacts q) q.answer (canonicalFacts p) p.answer) ∧
    (∃ h, IsHom h (canonicalFacts p) p.answer (canonicalFacts q) q.answer)

theorem HomEquiv.symm {q p : CQ} (h : HomEquiv q p) : HomEquiv p q := ⟨h.2, h.1⟩

theorem HomEquiv.answers_iff {q p : CQ} (h : HomEquiv q p) (I : Finset Atom) (a : List ℕ) :
    Answers q I a ↔ Answers p I a := by
  constructor
  · intro hq
    exact (contained_iff q p).mpr h.2 I a hq
  · intro hp
    exact (contained_iff p q).mpr h.1 I a hp

theorem HomEquiv.fits_iff {q p : CQ} (h : HomEquiv q p) (pos neg : List DataExample) :
    Fits q pos neg ↔ Fits p pos neg := by
  simp only [Fits, h.answers_iff]

theorem HomEquiv.contained_left_iff {q p : CQ} (h : HomEquiv q p) (r : CQ) :
    Contained r q ↔ Contained r p := by
  constructor
  · intro hc I a ha
    exact (h.answers_iff I a).mp (hc I a ha)
  · intro hc I a ha
    exact (h.answers_iff I a).mpr (hc I a ha)

/-! ## Cores -/

/-- Every finite data example has a core subinstance. -/
theorem exists_core (I : Finset Atom) (a : List ℕ) :
    ∃ C ⊆ I, IsCoreExample C a ∧ ∃ h, IsHom h I a C a := by
  classical
  have hex : ∃ n, ∃ C ⊆ I, C.card = n ∧ ∃ h, IsHom h I a C a :=
    ⟨I.card, I, subset_rfl, rfl, id, IsHom.id_of_subset subset_rfl⟩
  obtain ⟨C, hCI, hcard, h, hh⟩ := Nat.find_spec hex
  refine ⟨C, hCI, ?_, h, hh⟩
  intro g hg v hv
  by_contra hns
  push Not at hns
  set C' := C.image (renameAtom g) with hC'
  have hsub : C' ⊆ C := hg.image_subset
  obtain ⟨α, hα, hvα⟩ := hv
  have hαn : α ∉ C' := by
    intro hα'
    obtain ⟨β, hβ, hβα⟩ := Finset.mem_image.mp hα'
    rw [← hβα] at hvα
    simp only [renameAtom_snd, List.mem_map] at hvα
    obtain ⟨u, hu, rfl⟩ := hvα
    exact hns u ⟨β, hβ, hu⟩ rfl
  have hlt : C'.card < C.card :=
    Finset.card_lt_card ⟨hsub, fun hsup => hαn (hsup hα)⟩
  have hhom : IsHom (g ∘ h) I a C' a := by
    refine ⟨fun β hβ => ?_, ?_⟩
    · rw [← renameAtom_renameAtom]
      exact Finset.mem_image_of_mem _ (hh.1 β hβ)
    · rw [← List.map_map, hh.2, hg.2]
  have := Nat.find_min hex (hcard ▸ hlt)
  exact this ⟨C', hsub.trans hCI, rfl, g ∘ h, hhom⟩

theorem exists_isCoreOf (q : CQ) : ∃ C, IsCoreOf q C := by
  obtain ⟨C, hCI, hcore, h, hh⟩ := exists_core (canonicalFacts q) q.answer
  exact ⟨C, hCI, hcore, ⟨h, hh⟩, ⟨id, IsHom.id_of_subset hCI⟩⟩

/-- Safety: every answer variable occurs in a body atom. -/
def Safe (q : CQ) : Prop := ∀ v ∈ q.answer, ∃ α ∈ q.body, v ∈ α.2

theorem IsCoreOf.answer_mem_adom {q : CQ} {C : Finset Atom} (hC : IsCoreOf q C) (hs : Safe q) :
    ∀ v ∈ q.answer, v ∈ adom C := by
  intro v hv
  obtain ⟨h, hh⟩ := hC.2.2.1
  obtain ⟨α, hα, hvα⟩ := hs v hv
  have hhv : h v = v := by
    have := hh.2
    have hmem : h v ∈ q.answer.map h := List.mem_map_of_mem hv
    -- use the pointwise equality
    have key : ∀ l : List ℕ, ∀ w ∈ l, l.map h = l → h w = w := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih =>
        intro w hw heq
        simp only [List.map_cons, List.cons.injEq] at heq
        rcases List.mem_cons.mp hw with rfl | hw
        · exact heq.1
        · exact ih w hw heq.2
    exact key _ v hv this
  refine ⟨renameAtom h α, hh.1 α (List.mem_toFinset.mpr hα), ?_⟩
  simp only [renameAtom_snd, List.mem_map]
  exact ⟨v, hvα, hhv⟩

/-! ## Permutations -/

/-- A map injective on a finite set agrees there with a permutation of `ℕ`. -/
theorem exists_perm_eqOn (S : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f S) :
    ∃ σ : Equiv.Perm ℕ, ∀ x ∈ S, σ x = f x := by
  classical
  let e : {x // x ∈ S} ≃ {y // y ∈ S.image f} :=
    Equiv.ofBijective (fun x => ⟨f x, Finset.mem_image_of_mem f x.2⟩)
      ⟨fun x y hxy => Subtype.ext (hf x.2 y.2 (congrArg Subtype.val hxy)), fun y => by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have : Finite {x | x ∈ S} := S.finite_toSet.to_subtype
  refine ⟨e.extendSubtype, fun x hx => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e x hx]
  rfl

theorem image_renameAtom_perm_symm (σ : Equiv.Perm ℕ) (C : Finset Atom) :
    (C.image (renameAtom σ)).image (renameAtom σ.symm) = C := by
  rw [Finset.image_image]
  have : (renameAtom σ.symm ∘ renameAtom σ) = id := by
    ext1 α; simp [renameAtom_perm_symm]
  rw [this, Finset.image_id]

theorem isCoreExample_image_perm {C : Finset Atom} {a : List ℕ} (σ : Equiv.Perm ℕ)
    (hC : IsCoreExample C a) : IsCoreExample (C.image (renameAtom σ)) (a.map σ) := by
  intro g hg w hw
  let g' : ℕ → ℕ := σ.symm ∘ g ∘ σ
  have hg' : IsHom g' C a C a := by
    refine ⟨fun α hα => ?_, ?_⟩
    · have h1 := hg.1 _ (Finset.mem_image_of_mem (renameAtom σ) hα)
      obtain ⟨β, hβ, hβeq⟩ := Finset.mem_image.mp h1
      have : renameAtom g' α = β := by
        simp only [g']
        rw [← renameAtom_renameAtom, ← renameAtom_renameAtom, ← hβeq, renameAtom_perm_symm]
      rw [this]; exact hβ
    · have h2 := hg.2
      calc a.map g' = ((a.map σ).map g).map σ.symm := by
            simp only [g', List.map_map]
        _ = a := by rw [h2, List.map_map]; simp
  obtain ⟨v, hv, rfl⟩ := mem_adom_image.mp hw
  obtain ⟨u, hu, hgu⟩ := hC g' hg' v hv
  refine ⟨σ u, mem_adom_image.mpr ⟨u, hu, rfl⟩, ?_⟩
  simp only [g', Function.comp_apply] at hgu
  rw [← hgu]
  simp

theorem card_image_renameAtom_perm (σ : Equiv.Perm ℕ) (C : Finset Atom) :
    (C.image (renameAtom σ)).card = C.card :=
  Finset.card_image_of_injective _ (renameAtom_injective σ.injective)

theorem image_renameAtom_symmDiff (σ : Equiv.Perm ℕ) (A B : Finset Atom) :
    (symmDiff A B).image (renameAtom σ) =
      symmDiff (A.image (renameAtom σ)) (B.image (renameAtom σ)) :=
  Finset.image_symmDiff A B (renameAtom_injective σ.injective)

end Problem
