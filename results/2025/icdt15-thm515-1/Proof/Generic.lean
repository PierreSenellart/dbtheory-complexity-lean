import Mathlib

/-!
# Generic homomorphisms and cores

Atoms with values in an arbitrary type `V`: a relation symbol (a natural number) and a list of
values, the shape of `Problem.Atom` with `ℕ` replaced by `V`. Homomorphisms, active domains and
cores are defined for sets of such atoms, and we prove that they are transported along maps
of values that are injective on the values involved, and that finite data examples have cores.
-/

namespace EDF

/-- An atom with values in `V`. -/
abbrev GAtom (V : Type) := ℕ × List V

/-- Renaming the values of an atom. -/
def gmap {V W : Type} (h : V → W) (f : GAtom V) : GAtom W := (f.1, f.2.map h)

@[simp] theorem gmap_fst {V W : Type} (h : V → W) (f : GAtom V) : (gmap h f).1 = f.1 := rfl
@[simp] theorem gmap_snd {V W : Type} (h : V → W) (f : GAtom V) : (gmap h f).2 = f.2.map h := rfl

theorem gmap_gmap {U V W : Type} (g : V → W) (h : U → V) (f : GAtom U) :
    gmap g (gmap h f) = gmap (g ∘ h) f := by
  simp [gmap, List.map_map]

theorem gmap_id' {V : Type} (f : GAtom V) : gmap (fun v => v) f = f := by
  simp [gmap]

/-- `h` is a homomorphism from `(I, a)` to `(J, b)`. -/
def GIsHom {V W : Type} (I : Set (GAtom V)) (a : List V) (J : Set (GAtom W)) (b : List W)
    (h : V → W) : Prop :=
  (∀ f ∈ I, gmap h f ∈ J) ∧ a.map h = b

/-- Some homomorphism from `(I, a)` to `(J, b)` exists. -/
def GHomTo {V W : Type} (I : Set (GAtom V)) (a : List V) (J : Set (GAtom W)) (b : List W) :
    Prop :=
  ∃ h : V → W, GIsHom I a J b h

/-- The active domain. -/
def gadom {V : Type} (I : Set (GAtom V)) : Set V := {v | ∃ f ∈ I, v ∈ f.2}

/-- The values of a data example: active domain and tuple. -/
def gvals {V : Type} (I : Set (GAtom V)) (a : List V) : Set V := gadom I ∪ {v | v ∈ a}

/-- `(I, a)` is a core: every endomorphism is onto the active domain. -/
def GIsCore {V : Type} (I : Set (GAtom V)) (a : List V) : Prop :=
  ∀ h : V → V, GIsHom I a I a h → ∀ v ∈ gadom I, ∃ u ∈ gadom I, h u = v

/-- `C` is a core of `(I, a)`. -/
def GIsCoreOf {V : Type} (C I : Set (GAtom V)) (a : List V) : Prop :=
  C ⊆ I ∧ GIsCore C a ∧ GHomTo I a C a ∧ GHomTo C a I a

section Basic
variable {U V W : Type}

theorem gisHom_comp {I : Set (GAtom U)} {a : List U} {J : Set (GAtom V)} {b : List V}
    {K : Set (GAtom W)} {c : List W} {h : U → V} {g : V → W}
    (hh : GIsHom I a J b h) (hg : GIsHom J b K c g) : GIsHom I a K c (g ∘ h) := by
  refine ⟨fun f hf => ?_, ?_⟩
  · rw [← gmap_gmap]; exact hg.1 _ (hh.1 f hf)
  · rw [← List.map_map, hh.2, hg.2]

theorem ghomTo_trans {I : Set (GAtom U)} {a : List U} {J : Set (GAtom V)} {b : List V}
    {K : Set (GAtom W)} {c : List W} (h1 : GHomTo I a J b) (h2 : GHomTo J b K c) :
    GHomTo I a K c := by
  obtain ⟨h, hh⟩ := h1
  obtain ⟨g, hg⟩ := h2
  exact ⟨_, gisHom_comp hh hg⟩

theorem gisHom_id (I : Set (GAtom V)) (a : List V) {J : Set (GAtom V)} (hIJ : I ⊆ J) :
    GIsHom I a J a (fun v => v) := by
  refine ⟨fun f hf => ?_, by simp⟩
  rw [gmap_id']; exact hIJ hf

theorem ghomTo_of_subset {I J : Set (GAtom V)} (a : List V) (hIJ : I ⊆ J) : GHomTo I a J a :=
  ⟨_, gisHom_id I a hIJ⟩

theorem GIsHom.mono_left {I I' : Set (GAtom V)} {a : List V} {J : Set (GAtom W)} {b : List W}
    {h : V → W} (hh : GIsHom I a J b h) (hI : I' ⊆ I) : GIsHom I' a J b h :=
  ⟨fun f hf => hh.1 f (hI hf), hh.2⟩

theorem GHomTo.mono_left {I I' : Set (GAtom V)} {a : List V} {J : Set (GAtom W)} {b : List W}
    (hh : GHomTo I a J b) (hI : I' ⊆ I) : GHomTo I' a J b :=
  let ⟨h, hh⟩ := hh; ⟨h, hh.mono_left hI⟩

theorem GIsHom.mono_right {I : Set (GAtom V)} {a : List V} {J J' : Set (GAtom W)} {b : List W}
    {h : V → W} (hh : GIsHom I a J b h) (hJ : J ⊆ J') : GIsHom I a J' b h :=
  ⟨fun f hf => hJ (hh.1 f hf), hh.2⟩

theorem GHomTo.mono_right {I : Set (GAtom V)} {a : List V} {J J' : Set (GAtom W)} {b : List W}
    (hh : GHomTo I a J b) (hJ : J ⊆ J') : GHomTo I a J' b :=
  let ⟨h, hh⟩ := hh; ⟨h, hh.mono_right hJ⟩

theorem mem_gvals_of_atom {I : Set (GAtom V)} {a : List V} {f : GAtom V} (hf : f ∈ I) {v : V}
    (hv : v ∈ f.2) : v ∈ gvals I a := Or.inl ⟨f, hf, hv⟩

theorem mem_gvals_of_tuple {I : Set (GAtom V)} {a : List V} {v : V} (hv : v ∈ a) :
    v ∈ gvals I a := Or.inr hv

/-- Homomorphisms map values to values. -/
theorem GIsHom.mapsTo {I : Set (GAtom V)} {a : List V} {J : Set (GAtom W)} {b : List W}
    {h : V → W} (hh : GIsHom I a J b h) {v : V} (hv : v ∈ gvals I a) : h v ∈ gvals J b := by
  rcases hv with ⟨f, hf, hv⟩ | hv
  · exact Or.inl ⟨_, hh.1 f hf, List.mem_map_of_mem hv⟩
  · refine Or.inr ?_
    show h v ∈ b
    rw [← hh.2]; exact List.mem_map_of_mem hv

theorem GIsHom.mapsTo_adom {I : Set (GAtom V)} {a : List V} {J : Set (GAtom W)} {b : List W}
    {h : V → W} (hh : GIsHom I a J b h) {v : V} (hv : v ∈ gadom I) : h v ∈ gadom J := by
  obtain ⟨f, hf, hv⟩ := hv
  exact ⟨_, hh.1 f hf, List.mem_map_of_mem hv⟩

theorem gadom_image (σ : V → W) (I : Set (GAtom V)) : gadom (gmap σ '' I) = σ '' gadom I := by
  ext w
  simp only [gadom, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, hw⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    exact ⟨v, ⟨f, hf, hv⟩, rfl⟩
  · rintro ⟨v, ⟨f, hf, hv⟩, rfl⟩
    exact ⟨_, ⟨f, hf, rfl⟩, List.mem_map_of_mem hv⟩

theorem gvals_image (σ : V → W) (I : Set (GAtom V)) (a : List V) :
    gvals (gmap σ '' I) (a.map σ) = σ '' gvals I a := by
  rw [gvals, gvals, gadom_image, Set.image_union]
  congr 1
  ext w; simp

/-- Renaming the values of atoms by a map injective on a set containing them is injective. -/
theorem gmap_injOn {σ : V → W} {s : Set V} (hσ : Set.InjOn σ s) {f g : GAtom V}
    (hf : ∀ v ∈ f.2, v ∈ s) (hg : ∀ v ∈ g.2, v ∈ s) (h : gmap σ f = gmap σ g) : f = g := by
  simp only [gmap, Prod.mk.injEq] at h
  refine Prod.ext h.1 ?_
  exact list_map_injOn hσ hf hg h.2
where
  list_map_injOn {σ : V → W} {s : Set V} (hσ : Set.InjOn σ s) :
      ∀ {l l' : List V}, (∀ v ∈ l, v ∈ s) → (∀ v ∈ l', v ∈ s) → l.map σ = l'.map σ → l = l'
    | [], [], _, _, _ => rfl
    | [], _ :: _, _, _, h => by simp at h
    | _ :: _, [], _, _, h => by simp at h
    | x :: l, y :: l', hl, hl', h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hσ (hl x (by simp)) (hl' y (by simp)) h.1,
        list_map_injOn hσ (fun v hv => hl v (by simp [hv])) (fun v hv => hl' v (by simp [hv])) h.2]

theorem list_map_injOn {σ : V → W} {s : Set V} (hσ : Set.InjOn σ s) {l l' : List V}
    (hl : ∀ v ∈ l, v ∈ s) (hl' : ∀ v ∈ l', v ∈ s) (h : l.map σ = l'.map σ) : l = l' :=
  gmap_injOn.list_map_injOn hσ hl hl' h

end Basic

/-! ### Transport along renamings -/

section Transport
variable {V W V' W' : Type}

/-- A homomorphism renamed along commuting maps. -/
theorem GIsHom.rename {I : Set (GAtom V)} {a : List V} {J : Set (GAtom W)} {b : List W}
    {h : V → W} (hh : GIsHom I a J b h) (σ : V → V') (τ : W → W') (h' : V' → W')
    (hc : ∀ v ∈ gvals I a, h' (σ v) = τ (h v)) :
    GIsHom (gmap σ '' I) (a.map σ) (gmap τ '' J) (b.map τ) h' := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    refine ⟨gmap h f, hh.1 f hf, ?_⟩
    simp only [gmap, List.map_map, Prod.mk.injEq, true_and]
    apply List.map_congr_left
    intro v hv
    exact (hc v (mem_gvals_of_atom hf hv)).symm
  · rw [← hh.2, List.map_map, List.map_map]
    apply List.map_congr_left
    intro v hv
    exact hc v (mem_gvals_of_tuple hv)

/-- A renamed homomorphism, read back along commuting maps. -/
theorem GIsHom.unrename {I : Set (GAtom V)} {a : List V} {J : Set (GAtom W)} {b : List W}
    {σ : V → V'} {τ : W → W'} {h' : V' → W'}
    (hh : GIsHom (gmap σ '' I) (a.map σ) (gmap τ '' J) (b.map τ) h') (h : V → W)
    (hτ : Set.InjOn τ (gvals J b)) (hmaps : ∀ v ∈ gvals I a, h v ∈ gvals J b)
    (hc : ∀ v ∈ gvals I a, h' (σ v) = τ (h v)) : GIsHom I a J b h := by
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨g, hg, hgf⟩ := hh.1 _ ⟨f, hf, rfl⟩
    have : gmap τ g = gmap τ (gmap h f) := by
      rw [hgf, gmap_gmap, gmap_gmap]
      simp only [gmap, Prod.mk.injEq, true_and]
      apply List.map_congr_left
      intro v hv
      exact hc v (mem_gvals_of_atom hf hv)
    have := gmap_injOn hτ (fun v hv => mem_gvals_of_atom hg hv)
      (fun v hv => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        exact hmaps u (mem_gvals_of_atom hf hu)) this
    rw [← this]; exact hg
  · have h2 := hh.2
    rw [List.map_map] at h2
    have : (a.map h).map τ = b.map τ := by
      rw [← h2, List.map_map]
      apply List.map_congr_left
      intro v hv
      exact (hc v (mem_gvals_of_tuple hv)).symm
    refine list_map_injOn hτ (fun v hv => ?_) (fun v hv => mem_gvals_of_tuple hv) this
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact hmaps u (mem_gvals_of_tuple hu)

/-- Images of values under a homomorphism between renamed examples are renamed values. -/
theorem GIsHom.image_mem {I : Set (GAtom V)} {a : List V} {J : Set (GAtom W)} {b : List W}
    {σ : V → V'} {τ : W → W'} {h' : V' → W'}
    (hh : GIsHom (gmap σ '' I) (a.map σ) (gmap τ '' J) (b.map τ) h') {v : V}
    (hv : v ∈ gvals I a) : ∃ u ∈ gvals J b, τ u = h' (σ v) := by
  have := hh.mapsTo (v := σ v) (by rw [gvals_image]; exact ⟨v, hv, rfl⟩)
  rw [gvals_image] at this
  exact this

/-- **Homomorphism existence is invariant under renaming** of the values of the source and the
target by maps injective on their values. -/
theorem ghomTo_rename [Nonempty V] [Nonempty W] {I : Set (GAtom V)} {a : List V}
    {J : Set (GAtom W)} {b : List W} {σ : V → V'} {τ : W → W'}
    (hσ : Set.InjOn σ (gvals I a)) (hτ : Set.InjOn τ (gvals J b)) :
    GHomTo (gmap σ '' I) (a.map σ) (gmap τ '' J) (b.map τ) ↔ GHomTo I a J b := by
  constructor
  · rintro ⟨h', hh'⟩
    let h : V → W := fun v => Function.invFunOn τ (gvals J b) (h' (σ v))
    have key : ∀ v ∈ gvals I a, h v ∈ gvals J b ∧ τ (h v) = h' (σ v) := by
      intro v hv
      obtain ⟨u, hu, he⟩ := hh'.image_mem hv
      exact Function.invFunOn_pos ⟨u, hu, he⟩
    exact ⟨h, hh'.unrename h hτ (fun v hv => (key v hv).1) (fun v hv => (key v hv).2.symm)⟩
  · rintro ⟨h, hh⟩
    refine ⟨fun v' => τ (h (Function.invFunOn σ (gvals I a) v')), hh.rename σ τ _ ?_⟩
    intro v hv
    show τ (h (Function.invFunOn σ (gvals I a) (σ v))) = _
    rw [hσ.leftInvOn_invFunOn hv]

/-- Renaming only the source. -/
theorem ghomTo_rename_left [Nonempty V] [Nonempty W] {I : Set (GAtom V)} {a : List V}
    {J : Set (GAtom W)} {b : List W} {σ : V → V'} (hσ : Set.InjOn σ (gvals I a)) :
    GHomTo (gmap σ '' I) (a.map σ) J b ↔ GHomTo I a J b := by
  have := ghomTo_rename (J := J) (b := b) (τ := fun w => w) hσ (fun _ _ _ _ h => h)
  simpa [gmap_id'] using this

/-- Renaming only the target. -/
theorem ghomTo_rename_right [Nonempty V] [Nonempty W] {I : Set (GAtom V)} {a : List V}
    {J : Set (GAtom W)} {b : List W} {τ : W → W'} (hτ : Set.InjOn τ (gvals J b)) :
    GHomTo I a (gmap τ '' J) (b.map τ) ↔ GHomTo I a J b := by
  have := ghomTo_rename (I := I) (a := a) (σ := fun w => w) (fun _ _ _ _ h => h) hτ
  simpa [gmap_id'] using this

/-- **Being a core is invariant under renaming** by a map injective on the values. -/
theorem gisCore_rename [Nonempty V] {I : Set (GAtom V)} {a : List V} {σ : V → V'}
    (hσ : Set.InjOn σ (gvals I a)) : GIsCore (gmap σ '' I) (a.map σ) ↔ GIsCore I a := by
  constructor
  · intro hc h hh v hv
    let h' : V' → V' := fun v' => σ (h (Function.invFunOn σ (gvals I a) v'))
    have hcomm : ∀ v ∈ gvals I a, h' (σ v) = σ (h v) := by
      intro v hv; show σ (h (Function.invFunOn σ (gvals I a) (σ v))) = _
      rw [hσ.leftInvOn_invFunOn hv]
    have hh' := hh.rename σ σ h' hcomm
    obtain ⟨u', hu', he⟩ := hc h' hh' (σ v) (by rw [gadom_image]; exact ⟨v, hv, rfl⟩)
    rw [gadom_image] at hu'
    obtain ⟨u, hu, rfl⟩ := hu'
    refine ⟨u, hu, hσ (hh.mapsTo (Or.inl hu)) (Or.inl hv) ?_⟩
    rw [← hcomm u (Or.inl hu), he]
  · intro hc h' hh' v' hv'
    let h : V → V := fun v => Function.invFunOn σ (gvals I a) (h' (σ v))
    have key : ∀ v ∈ gvals I a, h v ∈ gvals I a ∧ σ (h v) = h' (σ v) := by
      intro v hv
      obtain ⟨u, hu, he⟩ := hh'.image_mem hv
      exact Function.invFunOn_pos ⟨u, hu, he⟩
    have hh := hh'.unrename h hσ (fun v hv => (key v hv).1) (fun v hv => (key v hv).2.symm)
    rw [gadom_image] at hv' ⊢
    obtain ⟨v, hv, rfl⟩ := hv'
    obtain ⟨u, hu, he⟩ := hc h hh v hv
    refine ⟨σ u, ⟨u, hu, rfl⟩, ?_⟩
    rw [← (key u (Or.inl hu)).2, he]

end Transport

/-! ### Existence of cores -/

section CoreExists
variable {V : Type}

theorem gmap_image_subset {I J : Set (GAtom V)} {a : List V} {h : V → V}
    (hh : GIsHom I a J a h) : gmap h '' I ⊆ J := by
  rintro _ ⟨f, hf, rfl⟩; exact hh.1 f hf

/-- **Every finite data example has a core.** -/
theorem exists_core [DecidableEq V] (I : Finset (GAtom V)) (a : List V) :
    ∃ C : Finset (GAtom V), GIsCoreOf (C : Set (GAtom V)) (I : Set (GAtom V)) a := by
  classical
  let S := I.powerset.filter (fun C : Finset (GAtom V) => GHomTo (I : Set (GAtom V)) a (C : Set (GAtom V)) a)
  have hI : I ∈ S := Finset.mem_filter.2 ⟨Finset.mem_powerset_self I,
    ghomTo_of_subset a subset_rfl⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image S Finset.card ⟨I, hI⟩
  obtain ⟨hCsub, hCI⟩ := Finset.mem_filter.1 hC
  have hCsub' : C ⊆ I := Finset.mem_powerset.1 hCsub
  refine ⟨C, Finset.coe_subset.2 hCsub', ?_, hCI, ghomTo_of_subset a (Finset.coe_subset.2 hCsub')⟩
  intro h hh v hv
  let C' := C.image (gmap h)
  have hC'sub : C' ⊆ C := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
    exact hh.1 g hg
  have hIC' : GHomTo (I : Set (GAtom V)) a (C' : Set (GAtom V)) a := by
    refine ghomTo_trans hCI ⟨h, fun f hf => ?_, hh.2⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hf)
  have hC'S : C' ∈ S := Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 (hC'sub.trans hCsub'), hIC'⟩
  have hcard := hmin C' hC'S
  have heq : C' = C := Finset.eq_of_subset_of_card_le hC'sub hcard
  obtain ⟨f, hf, hvf⟩ := hv
  rw [Finset.mem_coe, ← heq] at hf
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hvf
  exact ⟨u, ⟨g, hg, hu⟩, rfl⟩

/-- A set that is a core of itself. -/
theorem GIsCore.isCoreOf_self {C : Set (GAtom V)} {a : List V} (hc : GIsCore C a) :
    GIsCoreOf C C a :=
  ⟨subset_rfl, hc, ghomTo_of_subset a subset_rfl, ghomTo_of_subset a subset_rfl⟩

end CoreExists

end EDF
