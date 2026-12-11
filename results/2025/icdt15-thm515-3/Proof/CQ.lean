import Problem

/-!
# Basic theory of conjunctive queries, homomorphisms, cores and edit distance

Auxiliary lemmas about the notions of `Problem.lean`.
-/

open Problem

namespace PF

/-! ### Atoms and renamings -/

theorem Atom.rename_rename (f g : ℕ → ℕ) (α : Atom) :
    (α.rename g).rename f = α.rename (f ∘ g) := by
  simp [Atom.rename, List.map_map]

@[simp] theorem Atom.rename_id' (α : Atom) : α.rename id = α := by
  cases α; simp [Atom.rename]

@[simp] theorem Atom.rename_rel (f : ℕ → ℕ) (α : Atom) : (α.rename f).rel = α.rel := rfl

@[simp] theorem Atom.rename_args (f : ℕ → ℕ) (α : Atom) : (α.rename f).args = α.args.map f := rfl

@[simp] theorem Atom.symbol_rename (f : ℕ → ℕ) (α : Atom) : (α.rename f).symbol = α.symbol := by
  simp [Atom.symbol, Atom.rename]

theorem Atom.ext' {α β : Atom} (h1 : α.rel = β.rel) (h2 : α.args = β.args) : α = β := by
  cases α; cases β; simp_all

theorem Atom.rename_congr {f g : ℕ → ℕ} {α : Atom} (h : ∀ v ∈ α.args, f v = g v) :
    α.rename f = α.rename g := by
  refine Atom.ext' rfl ?_
  simp only [Atom.rename_args]
  exact List.map_congr_left h

theorem Atom.rename_inj_of_injOn {f : ℕ → ℕ} {α β : Atom}
    (hf : ∀ u ∈ α.args, ∀ v ∈ β.args, f u = f v → u = v)
    (h : α.rename f = β.rename f) : α = β := by
  have h1 : α.rel = β.rel := by simpa using congrArg Atom.rel h
  have h2 : α.args.map f = β.args.map f := by simpa using congrArg Atom.args h
  apply Atom.ext' h1
  clear h h1
  obtain ⟨r, a⟩ := α
  obtain ⟨r', b⟩ := β
  simp only at hf h2 ⊢
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h2
    | cons y b =>
      simp only [List.map_cons, List.cons.injEq] at h2
      have hxy : x = y := hf x (by simp) y (by simp) h2.1
      subst hxy
      have := ih b (fun u hu v hv huv => hf u (by simp [hu]) v (by simp [hv]) huv) h2.2
      rw [this]

theorem Atom.rename_injective {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (Atom.rename f) :=
  fun _ _ h => Atom.rename_inj_of_injOn (fun _ _ _ _ huv => hf huv) h

theorem mem_adom {I : Finset Atom} {v : ℕ} : v ∈ adom I ↔ ∃ f ∈ I, v ∈ f.args := by
  simp [adom]

theorem adom_mono {I J : Finset Atom} (h : I ⊆ J) : adom I ⊆ adom J := by
  intro v hv
  obtain ⟨f, hf, hv⟩ := mem_adom.mp hv
  exact mem_adom.mpr ⟨f, h hf, hv⟩

theorem adom_image (h : ℕ → ℕ) (I : Finset Atom) :
    adom (I.image (Atom.rename h)) = (adom I).image h := by
  ext v
  rw [mem_adom, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, hv⟩
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    simp only [Atom.rename_args, List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨u, mem_adom.mpr ⟨g, hg, hu⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨g, hg, hu⟩ := mem_adom.mp hu
    exact ⟨g.rename h, Finset.mem_image_of_mem _ hg,
      by simp only [Atom.rename_args]; exact List.mem_map_of_mem hu⟩

/-! ### Homomorphisms -/

theorem _root_.Problem.IsHom.comp {e₁ e₂ e₃ : Ex} {g f : ℕ → ℕ} (hg : IsHom e₁ e₂ g) (hf : IsHom e₂ e₃ f) :
    IsHom e₁ e₃ (f ∘ g) := by
  refine ⟨?_, fun α hα => ?_⟩
  · rw [← List.map_map, hg.1, hf.1]
  · rw [← Atom.rename_rename]; exact hf.2 _ (hg.2 α hα)

theorem _root_.Problem.HomTo.trans {e₁ e₂ e₃ : Ex} (h₁ : HomTo e₁ e₂) (h₂ : HomTo e₂ e₃) : HomTo e₁ e₃ := by
  obtain ⟨g, hg⟩ := h₁
  obtain ⟨f, hf⟩ := h₂
  exact ⟨f ∘ g, hg.comp hf⟩

theorem _root_.Problem.IsHom.id_of_subset {I J : Finset Atom} {a : List ℕ} (h : I ⊆ J) : IsHom (I, a) (J, a) id :=
  ⟨by simp, fun α hα => by simpa using h hα⟩

theorem _root_.Problem.HomTo.of_subset {I J : Finset Atom} {a : List ℕ} (h : I ⊆ J) : HomTo (I, a) (J, a) :=
  ⟨id, IsHom.id_of_subset h⟩

theorem _root_.Problem.HomTo.refl (e : Ex) : HomTo e e := ⟨id, by simp [IsHom]⟩

theorem _root_.Problem.IsHom.image {I : Finset Atom} {a : List ℕ} (h : ℕ → ℕ) :
    IsHom (I, a) (I.image (Atom.rename h), a.map h) h :=
  ⟨rfl, fun α hα => Finset.mem_image_of_mem _ hα⟩

/-- `Answers` is a homomorphism from the canonical example. -/
theorem answers_iff_homTo (q : CQ) (I : Finset Atom) (a : List ℕ) :
    Answers q I a ↔ HomTo q.canonical (I, a) := by
  simp [Answers, HomTo, IsHom, CQ.canonical]

theorem _root_.Problem.IsHom.maps_adom {e e' : Ex} {h : ℕ → ℕ} (hh : IsHom e e' h) {v : ℕ}
    (hv : v ∈ adom e.1) : h v ∈ adom e'.1 := by
  obtain ⟨f, hf, hv⟩ := mem_adom.mp hv
  exact mem_adom.mpr ⟨f.rename h, hh.2 f hf, by simp only [Atom.rename_args]; exact List.mem_map_of_mem hv⟩

/-! ### Extending injective maps to permutations -/

theorem exists_perm_extend (S : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f S) :
    ∃ σ : Equiv.Perm ℕ, ∀ x ∈ S, σ x = f x := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun x : S => (x : ℕ)) (fun x : S => f x)
    Subtype.val_injective (fun x y hxy => Subtype.ext (hf x.2 y.2 hxy))
  exact ⟨σ, fun x hx => hσ ⟨x, hx⟩⟩

/-! ### Cores -/

/-- An endomorphism of a core is a bijection of its active domain. -/
theorem _root_.Problem.IsCoreEx.injOn {e : Ex} (hc : IsCoreEx e) {h : ℕ → ℕ} (hh : IsHom e e h) :
    Set.InjOn h (adom e.1) := by
  have hmaps : Set.MapsTo h (adom e.1 : Set ℕ) (adom e.1 : Set ℕ) :=
    fun v hv => hh.maps_adom hv
  have hsurj : Set.SurjOn h (adom e.1 : Set ℕ) (adom e.1 : Set ℕ) := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := hc h hh v hv
    exact ⟨u, hu, huv⟩
  exact ((Set.Finite.surjOn_iff_bijOn_of_mapsTo (Finset.finite_toSet _) hmaps).mp hsurj).injOn

/-- Existence of cores. -/
theorem exists_core (q : CQ) : ∃ C, IsCoreOf C q := by
  classical
  let S := (q.body.toFinset.powerset).filter (fun C => HomTo q.canonical (C, q.head))
  have hne : S.Nonempty := ⟨q.body.toFinset, by
    simp only [S, Finset.mem_filter, Finset.mem_powerset, subset_refl, true_and]
    exact HomTo.refl _⟩
  obtain ⟨C, hCS, hmin⟩ := S.exists_min_image Finset.card hne
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hCS
  obtain ⟨hsub, hhom⟩ := hCS
  refine ⟨C, hsub, ?_, hhom, HomTo.of_subset hsub⟩
  intro h hh v hv
  by_contra hcon
  push Not at hcon
  let C₂ := C.image (Atom.rename h)
  have hC₂ : C₂ ⊆ C := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    exact hh.2 g hg
  obtain ⟨f, hf, hvf⟩ := mem_adom.mp hv
  have hfC₂ : f ∉ C₂ := by
    intro hfi
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hfi
    simp only [Atom.rename_args, List.mem_map] at hvf
    obtain ⟨u, hu, rfl⟩ := hvf
    exact hcon u (mem_adom.mpr ⟨g, hg, hu⟩) rfl
  have hlt : C₂.card < C.card := Finset.card_lt_card ⟨hC₂, fun hh' => hfC₂ (hh' hf)⟩
  have hmem : C₂ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hC₂.trans hsub, hhom.trans ⟨h, ?_⟩⟩
    refine ⟨?_, fun α hα => Finset.mem_image_of_mem _ hα⟩
    exact hh.1
  exact absurd (hmin C₂ hmem) (not_le.mpr hlt)

/-- Two homomorphically equivalent cores are isomorphic: any homomorphism
between them is a bijection on active domains mapping the facts onto the facts. -/
theorem core_hom_bij {C₁ C₂ : Finset Atom} {a₁ a₂ : List ℕ}
    (hc₁ : IsCoreEx (C₁, a₁)) (hc₂ : IsCoreEx (C₂, a₂))
    {f g : ℕ → ℕ} (hf : IsHom (C₁, a₁) (C₂, a₂) f) (hg : IsHom (C₂, a₂) (C₁, a₁) g) :
    Set.InjOn f (adom C₁) ∧ C₁.image (Atom.rename f) = C₂ := by
  classical
  have hgf := hf.comp hg
  have hfg := hg.comp hf
  have hinj₁ : Set.InjOn (g ∘ f) (adom C₁) := hc₁.injOn hgf
  have hinj₂ : Set.InjOn (f ∘ g) (adom C₂) := hc₂.injOn hfg
  have hfinj : Set.InjOn f (adom C₁) := fun x hx y hy hxy => hinj₁ hx hy (by simp [hxy])
  have hginj : Set.InjOn g (adom C₂) := fun x hx y hy hxy => hinj₂ hx hy (by simp [hxy])
  refine ⟨hfinj, ?_⟩
  have hsub : C₁.image (Atom.rename f) ⊆ C₂ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hf.2 y hy
  have hsub' : C₂.image (Atom.rename g) ⊆ C₁ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hg.2 y hy
  have hcard₁ : (C₁.image (Atom.rename f)).card = C₁.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    refine Atom.rename_inj_of_injOn (fun u hu v hv huv => ?_) hxy
    exact hfinj (mem_adom.mpr ⟨x, hx, hu⟩) (mem_adom.mpr ⟨y, hy, hv⟩) huv
  have hcard₂ : (C₂.image (Atom.rename g)).card = C₂.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    refine Atom.rename_inj_of_injOn (fun u hu v hv huv => ?_) hxy
    exact hginj (mem_adom.mpr ⟨x, hx, hu⟩) (mem_adom.mpr ⟨y, hy, hv⟩) huv
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_le_card hsub'
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- A homomorphism between equivalent cores, which agrees with the head map,
extends to a permutation mapping one core onto the other. -/
theorem core_iso_perm {C₁ C₂ : Finset Atom} {a₁ a₂ : List ℕ}
    (hc₁ : IsCoreEx (C₁, a₁)) (hc₂ : IsCoreEx (C₂, a₂))
    {f g : ℕ → ℕ} (hf : IsHom (C₁, a₁) (C₂, a₂) f) (hg : IsHom (C₂, a₂) (C₁, a₁) g) :
    ∃ σ : Equiv.Perm ℕ, a₁.map σ = a₂ ∧ C₁.image (Atom.rename σ) = C₂ := by
  classical
  obtain ⟨hinj, himg⟩ := core_hom_bij hc₁ hc₂ hf hg
  obtain ⟨hinj', himg'⟩ := core_hom_bij hc₂ hc₁ hg hf
  -- f is injective on adom C₁ ∪ a₁
  have hmap : a₁.map f = a₂ := hf.1
  have hmapg : a₂.map g = a₁ := hg.1
  have hS : Set.InjOn f ((adom C₁ ∪ a₁.toFinset : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, List.mem_toFinset] at hx hy
    -- g ∘ f is the identity on a₁
    have hgf_a : ∀ z ∈ a₁, g (f z) = z := by
      intro z hz
      have hlen : (a₁.map (g ∘ f)) = a₁ := by rw [← List.map_map, hmap, hmapg]
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      have := congrArg (fun l => l[i]?) hlen
      simpa [List.getElem?_map, hi] using this
    -- f maps adom C₁ into adom C₂ and g maps adom C₂ into adom C₁
    have hfa : ∀ z ∈ adom C₁, f z ∈ adom C₂ := fun z hz => hf.maps_adom hz
    have hga : ∀ z ∈ adom C₂, g z ∈ adom C₁ := fun z hz => hg.maps_adom hz
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hinj hx hy hxy
    · -- y ∈ a₁ ; f y = f x ∈ adom C₂ so y = g (f y) ∈ adom C₁
      have : y ∈ adom C₁ := by rw [← hgf_a y hy, ← hxy]; exact hga _ (hfa x hx)
      exact hinj hx this hxy
    · have : x ∈ adom C₁ := by rw [← hgf_a x hx, hxy]; exact hga _ (hfa y hy)
      exact hinj this hy hxy
    · rw [← hgf_a x hx, ← hgf_a y hy, hxy]
  obtain ⟨σ, hσ⟩ := exists_perm_extend _ f hS
  refine ⟨σ, ?_, ?_⟩
  · rw [← hmap]
    exact List.map_congr_left fun z hz => hσ z (by simp [hz])
  · rw [← himg]
    apply Finset.image_congr
    intro x hx
    apply Atom.rename_congr
    intro v hv
    exact hσ v (Finset.mem_union_left _ (mem_adom.mpr ⟨x, hx, hv⟩))


/-- Renaming a core by a permutation gives a core. -/
theorem _root_.Problem.IsCoreEx.perm {C : Finset Atom} {a : List ℕ} (hc : IsCoreEx (C, a)) (σ : Equiv.Perm ℕ) :
    IsCoreEx (C.image (Atom.rename σ), a.map σ) := by
  classical
  intro h hh v hv
  -- conjugate h by σ
  have hh' : IsHom (C, a) (C, a) (σ.symm ∘ h ∘ σ) := by
    refine ⟨?_, fun α hα => ?_⟩
    · have := hh.1
      simp only at this ⊢
      rw [← List.map_map, ← List.map_map, this, List.map_map]
      simp
    · have h1 : (α.rename σ).rename h ∈ C.image (Atom.rename σ) :=
        hh.2 _ (Finset.mem_image_of_mem _ hα)
      obtain ⟨β, hβ, hβe⟩ := Finset.mem_image.mp h1
      have : α.rename (σ.symm ∘ h ∘ σ) = β := by
        rw [← Atom.rename_rename, ← Atom.rename_rename, ← hβe, Atom.rename_rename]
        simp
      rw [this]; exact hβ
  simp only [adom_image, Finset.mem_image] at hv ⊢
  obtain ⟨w, hw, rfl⟩ := hv
  obtain ⟨u, hu, huw⟩ := hc _ hh' w hw
  refine ⟨σ u, ⟨u, hu, rfl⟩, ?_⟩
  simp only [Function.comp] at huw
  rw [← huw]; simp

/-! ### Symmetric differences -/

/-- The symmetric difference of two sets of atoms, as in the definition of
`editDistValues`. -/
def sd (A B : Finset Atom) : Finset Atom := (A \ B) ∪ (B \ A)

theorem sd_comm (A B : Finset Atom) : sd A B = sd B A := by
  simp [sd, Finset.union_comm]

theorem sd_image {r : Atom → Atom} (hr : Function.Injective r) (A B : Finset Atom) :
    sd (A.image r) (B.image r) = (sd A B).image r := by
  simp [sd, Finset.image_union, Finset.image_sdiff _ _ hr]

theorem card_sd_image {r : Atom → Atom} (hr : Function.Injective r) (A B : Finset Atom) :
    (sd (A.image r) (B.image r)).card = (sd A B).card := by
  rw [sd_image hr, Finset.card_image_of_injective _ hr]

theorem card_sd_le (A B : Finset Atom) (D E : Finset Atom) (hD : A \ B ⊆ D) (hE : B \ A ⊆ E) :
    (sd A B).card ≤ D.card + E.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_le_card hD) (Finset.card_le_card hE))

theorem perm_rename_injective (σ : Equiv.Perm ℕ) : Function.Injective (Atom.rename σ) :=
  Atom.rename_injective σ.injective

theorem image_rename_perm_symm (σ : Equiv.Perm ℕ) (A : Finset Atom) :
    (A.image (Atom.rename σ)).image (Atom.rename σ.symm) = A := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := A)]
  apply Finset.image_congr
  intro α _
  simp [Function.comp, Atom.rename_rename]

theorem image_rename_mul (σ ρ : Equiv.Perm ℕ) (A : Finset Atom) :
    A.image (Atom.rename (σ * ρ : Equiv.Perm ℕ)) =
      (A.image (Atom.rename ρ)).image (Atom.rename σ) := by
  rw [Finset.image_image]
  apply Finset.image_congr
  intro α _
  simp [Function.comp, Atom.rename_rename]

@[simp] theorem Atom.rename_id_fun : Atom.rename id = id := funext Atom.rename_id'

/-! ### Edit distance -/

theorem editDist_le {q p : CQ} {n : ℕ} (h : n ∈ editDistValues q p) : editDist q p ≤ n :=
  Nat.sInf_le h

theorem editDist_mem {q p : CQ} (h : (editDistValues q p).Nonempty) :
    editDist q p ∈ editDistValues q p :=
  Nat.sInf_mem h

/-- A permutation mapping one repetition-free list onto another of the same length. -/
theorem exists_perm_map_list {a b : List ℕ} (ha : a.Nodup) (hb : b.Nodup)
    (hl : a.length = b.length) : ∃ σ : Equiv.Perm ℕ, a.map σ = b := by
  classical
  let f : ℕ → ℕ := fun v => b.getD (a.idxOf v) 0
  have hfa : ∀ i (hi : i < a.length), f a[i] = b[i]'(hl ▸ hi) := by
    intro i hi
    simp only [f, ha.idxOf_getElem i hi]
    simp [List.getD_eq_getElem?_getD, hl ▸ hi]
  have hinj : Set.InjOn f (a.toFinset : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, List.mem_toFinset] at hx hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rw [hfa i hi, hfa j hj] at hxy
    have := (hb.getElem_inj_iff).mp hxy
    simp [this]
  obtain ⟨σ, hσ⟩ := exists_perm_extend _ f hinj
  refine ⟨σ, List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_⟩
  simp only [List.getElem_map]
  rw [hσ _ (by simp), hfa i (by simpa using h1)]

theorem editDistValues_nonempty {q p : CQ} (hq : q.head.Nodup) (hp : p.head.Nodup)
    (hl : p.head.length = q.head.length) : (editDistValues q p).Nonempty := by
  obtain ⟨C₁, h₁⟩ := exists_core q
  obtain ⟨C₂, h₂⟩ := exists_core p
  obtain ⟨σ, hσ⟩ := exists_perm_map_list hp hq hl
  exact ⟨_, C₁, C₂, σ, h₁, h₂, hσ, rfl⟩

/-- The edit distance can be computed against any fixed core of the first query. -/
theorem mem_editDistValues_iff {q p : CQ} {C : Finset Atom} (hC : IsCoreOf C q) {n : ℕ} :
    n ∈ editDistValues q p ↔ ∃ (C₂ : Finset Atom) (ρ : Equiv.Perm ℕ),
      IsCoreOf C₂ p ∧ p.head.map ρ = q.head ∧ n = (sd C (C₂.image (Atom.rename ρ))).card := by
  constructor
  · rintro ⟨C₁, C₂, ρ, h₁, h₂, hρ, rfl⟩
    -- C and C₁ are isomorphic cores of q
    obtain ⟨f, hf⟩ := hC.2.2.2.trans h₁.2.2.1
    obtain ⟨g, hg⟩ := h₁.2.2.2.trans hC.2.2.1
    obtain ⟨σ, hσh, hσC⟩ := core_iso_perm hC.2.1 h₁.2.1 hf hg
    refine ⟨C₂, σ.symm * ρ, h₂, ?_, ?_⟩
    · have : q.head.map σ.symm = q.head := by
        conv_lhs => rw [← hσh]
        rw [List.map_map]; simp
      rw [Equiv.Perm.coe_mul, ← List.map_map, hρ, this]
    · rw [← hσC]
      change (sd _ _).card = _
      rw [← card_sd_image (perm_rename_injective σ.symm), image_rename_perm_symm,
        image_rename_mul]
  · rintro ⟨C₂, ρ, h₂, hρ, rfl⟩
    exact ⟨C, C₂, ρ, hC, h₂, hρ, rfl⟩

/-- The empty Boolean query. -/
def qEmpty : CQ := ⟨[], []⟩

theorem isCoreOf_qEmpty_iff (C : Finset Atom) : IsCoreOf C qEmpty ↔ C = ∅ := by
  constructor
  · intro h
    exact Finset.subset_empty.mp (by simpa [qEmpty] using h.1)
  · rintro rfl
    refine ⟨by simp, ?_, ⟨id, by simp [IsHom, qEmpty, CQ.canonical]⟩, ⟨id, by simp [IsHom, qEmpty, CQ.canonical]⟩⟩
    intro h _ v hv
    simp [adom] at hv

/-- The edit distance from the empty Boolean query is the size of a core. -/
theorem mem_editDistValues_qEmpty {p : CQ} (hp : p.head = []) {n : ℕ} :
    n ∈ editDistValues qEmpty p ↔ ∃ C₂, IsCoreOf C₂ p ∧ n = C₂.card := by
  rw [mem_editDistValues_iff ((isCoreOf_qEmpty_iff ∅).mpr rfl)]
  constructor
  · rintro ⟨C₂, ρ, h₂, -, rfl⟩
    refine ⟨C₂, h₂, ?_⟩
    simp [sd, Finset.card_image_of_injective _ (perm_rename_injective ρ)]
  · rintro ⟨C₂, h₂, rfl⟩
    refine ⟨C₂, 1, h₂, by simp [hp, qEmpty], ?_⟩
    simp [sd, Finset.card_image_of_injective _ (perm_rename_injective 1)]

end PF
