import Problem

/-!
# Basic facts about conjunctive queries, homomorphisms and cores
-/

namespace Problem

open Finset

theorem mem_canonicalFacts {q : CQ} {α : Atom} : α ∈ canonicalFacts q ↔ α ∈ q.body :=
  List.mem_toFinset

theorem renameAtom_comp (g h : ℕ → ℕ) (α : Atom) :
    renameAtom (g ∘ h) α = renameAtom g (renameAtom h α) := by
  simp [renameAtom, List.map_map]

theorem renameAtom_id (α : Atom) : renameAtom id α = α := by
  simp [renameAtom]

theorem answers_iff_hom {q : CQ} {I : Finset Atom} {a : List ℕ} :
    Answers q I a ↔ ∃ h, IsHom h (canonicalFacts q) q.answer I a := by
  simp [Answers, IsHom, mem_canonicalFacts]

theorem IsHom.comp {h g : ℕ → ℕ} {I J K : Finset Atom} {a b c : List ℕ}
    (hh : IsHom h I a J b) (hg : IsHom g J b K c) : IsHom (g ∘ h) I a K c := by
  refine ⟨fun α hα => ?_, ?_⟩
  · rw [renameAtom_comp]; exact hg.1 _ (hh.1 α hα)
  · rw [← List.map_map, hh.2, hg.2]

theorem isHom_id (I : Finset Atom) (a : List ℕ) : IsHom id I a I a :=
  ⟨fun α hα => by rwa [renameAtom_id], by simp⟩

theorem isHom_id_of_subset {I J : Finset Atom} (hIJ : I ⊆ J) (a : List ℕ) : IsHom id I a J a :=
  ⟨fun α hα => by rw [renameAtom_id]; exact hIJ hα, by simp⟩

theorem answers_of_hom {q : CQ} {I J : Finset Atom} {a b : List ℕ} {g : ℕ → ℕ}
    (hq : Answers q I a) (hg : IsHom g I a J b) : Answers q J b := by
  rw [answers_iff_hom] at *
  obtain ⟨h, hh⟩ := hq
  exact ⟨g ∘ h, hh.comp hg⟩

theorem answers_self (q : CQ) : Answers q (canonicalFacts q) q.answer :=
  answers_iff_hom.mpr ⟨id, isHom_id _ _⟩

/-- Chandra–Merlin. -/
theorem contained_iff {q p : CQ} : Contained q p ↔ Answers p (canonicalFacts q) q.answer := by
  constructor
  · intro h; exact h _ _ (answers_self q)
  · intro h I a hq
    rw [answers_iff_hom] at hq
    obtain ⟨g, hg⟩ := hq
    exact answers_of_hom h hg

/-- Two queries related by homomorphisms both ways (on their canonical examples) have the same
answers. -/
theorem answers_congr {p p' : CQ} {f g : ℕ → ℕ}
    (hf : IsHom f (canonicalFacts p) p.answer (canonicalFacts p') p'.answer)
    (hg : IsHom g (canonicalFacts p') p'.answer (canonicalFacts p) p.answer)
    (I : Finset Atom) (a : List ℕ) : Answers p I a ↔ Answers p' I a := by
  constructor
  · intro h
    rw [answers_iff_hom] at h ⊢
    obtain ⟨k, hk⟩ := h
    exact ⟨k ∘ g, hg.comp hk⟩
  · intro h
    rw [answers_iff_hom] at h ⊢
    obtain ⟨k, hk⟩ := h
    exact ⟨k ∘ f, hf.comp hk⟩

theorem fits_congr {p p' : CQ} {f g : ℕ → ℕ}
    (hf : IsHom f (canonicalFacts p) p.answer (canonicalFacts p') p'.answer)
    (hg : IsHom g (canonicalFacts p') p'.answer (canonicalFacts p) p.answer)
    (pos neg : List DataExample) : Fits p pos neg ↔ Fits p' pos neg := by
  unfold Fits
  simp only [answers_congr hf hg]

theorem contained_congr {q p p' : CQ} {f g : ℕ → ℕ}
    (hf : IsHom f (canonicalFacts p) p.answer (canonicalFacts p') p'.answer)
    (hg : IsHom g (canonicalFacts p') p'.answer (canonicalFacts p) p.answer) :
    Contained q p ↔ Contained q p' := by
  simp only [contained_iff, answers_congr hf hg]

/-! ### Active domains -/

theorem mem_adom {I : Finset Atom} {v : ℕ} : v ∈ adom I ↔ ∃ α ∈ I, v ∈ α.2 := Iff.rfl

theorem adom_finite (I : Finset Atom) : (adom I).Finite := by
  have : adom I = ⋃ α ∈ I, {v | v ∈ α.2} := by
    ext v; simp [adom]
  rw [this]
  exact Set.Finite.biUnion I.finite_toSet fun α _ => (α.2.finite_toSet)

theorem adom_mono {I J : Finset Atom} (h : I ⊆ J) : adom I ⊆ adom J := by
  rintro v ⟨α, hα, hv⟩; exact ⟨α, h hα, hv⟩

theorem mapsTo_adom {h : ℕ → ℕ} {I J : Finset Atom} (hh : ∀ α ∈ I, renameAtom h α ∈ J) :
    Set.MapsTo h (adom I) (adom J) := by
  rintro v ⟨α, hα, hv⟩
  exact ⟨renameAtom h α, hh α hα, by simp [renameAtom]; exact ⟨v, hv, rfl⟩⟩

/-- On atoms with arguments in a set where `h` is injective, `renameAtom h` is injective. -/
theorem renameAtom_injOn {h : ℕ → ℕ} {I : Finset Atom} (hinj : Set.InjOn h (adom I)) :
    Set.InjOn (renameAtom h) (I : Set Atom) := by
  intro α hα β hβ heq
  simp only [renameAtom, Prod.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  refine Prod.ext h1 ?_
  have hl : α.2.length = β.2.length := by
    have := congrArg List.length h2; simpa using this
  apply List.ext_getElem hl
  intro i hi hi'
  have := congrArg (fun l => l[i]?) h2
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at this
  simp only [Option.map_some, Option.some.injEq] at this
  exact hinj ⟨α, hα, List.getElem_mem hi⟩ ⟨β, hβ, List.getElem_mem hi'⟩ this

/-! ### Cores -/

/-- Every canonical example has a core. -/
theorem exists_core (p : CQ) : ∃ C, IsCoreOf p C := by
  classical
  let S := (canonicalFacts p).powerset.filter
    (fun C => ∃ h, IsHom h (canonicalFacts p) p.answer C p.answer)
  have hS : (canonicalFacts p) ∈ S := by
    simp only [S, mem_filter, mem_powerset, subset_refl, true_and]
    exact ⟨id, isHom_id _ _⟩
  obtain ⟨C, hCS, hmin⟩ := S.exists_min_image Finset.card ⟨_, hS⟩
  simp only [S, mem_filter, mem_powerset] at hCS
  obtain ⟨hsub, f, hf⟩ := hCS
  refine ⟨C, hsub, ?_, ⟨f, hf⟩, ⟨id, isHom_id_of_subset hsub _⟩⟩
  intro h hh v hv
  by_contra hne
  push Not at hne
  let C' := C.image (renameAtom h)
  have hC'sub : C' ⊆ C := by
    intro β hβ
    simp only [C', mem_image] at hβ
    obtain ⟨α, hα, rfl⟩ := hβ
    exact hh.1 α hα
  have hC'S : C' ∈ S := by
    simp only [S, mem_filter, mem_powerset]
    refine ⟨hC'sub.trans hsub, h ∘ f, ?_⟩
    exact hf.comp ⟨fun α hα => mem_image_of_mem _ hα, hh.2⟩
  obtain ⟨α, hα, hvα⟩ := hv
  have hαC' : α ∉ C' := by
    intro hα'
    simp only [C', mem_image] at hα'
    obtain ⟨β, hβ, rfl⟩ := hα'
    simp only [renameAtom, List.mem_map] at hvα
    obtain ⟨u, hu, rfl⟩ := hvα
    exact hne u ⟨β, hβ, hu⟩ rfl
  have hlt : C'.card < C.card :=
    Finset.card_lt_card ⟨hC'sub, fun hsub' => hαC' (hsub' hα)⟩
  exact absurd (hmin C' hC'S) (not_le.mpr hlt)

/-- An endomorphism of a core example is a bijection of its active domain. -/
theorem core_endo_injOn {I : Finset Atom} {a : List ℕ} (hc : IsCoreExample I a) {h : ℕ → ℕ}
    (hh : IsHom h I a I a) : Set.InjOn h (adom I) := by
  have hm := mapsTo_adom hh.1
  have hs : Set.SurjOn h (adom I) (adom I) := fun v hv => hc h hh v hv
  exact ((adom_finite I).surjOn_iff_bijOn_of_mapsTo hm).mp hs |>.injOn

/-- If the canonical example of `p` is a core, its only core is itself. -/
theorem isCoreOf_eq_of_core {p : CQ} (hp : IsCoreExample (canonicalFacts p) p.answer) {C : Finset Atom}
    (hC : IsCoreOf p C) : C = canonicalFacts p := by
  classical
  obtain ⟨hsub, _, ⟨f, hf⟩, _⟩ := hC
  have hf' : IsHom f (canonicalFacts p) p.answer (canonicalFacts p) p.answer :=
    ⟨fun α hα => hsub (hf.1 α hα), hf.2⟩
  have hinj := core_endo_injOn hp hf'
  have hinjA := renameAtom_injOn hinj
  have himg : (canonicalFacts p).image (renameAtom f) ⊆ C := by
    intro β hβ; simp only [mem_image] at hβ; obtain ⟨α, hα, rfl⟩ := hβ; exact hf.1 α hα
  have hcard : ((canonicalFacts p).image (renameAtom f)).card = (canonicalFacts p).card :=
    Finset.card_image_of_injOn hinjA
  apply Finset.eq_of_subset_of_card_le hsub
  rw [← hcard]; exact Finset.card_le_card himg

end Problem
