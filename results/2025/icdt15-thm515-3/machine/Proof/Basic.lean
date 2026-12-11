import Problem

/-!
# Basic semantic facts about atoms, homomorphisms, cores and the edit distance
-/

namespace Problem

open Finset

/-! ### Atoms and renaming -/

@[simp] lemma Atom.rename_rel (h : ℕ → ℕ) (α : Atom) : (α.rename h).rel = α.rel := rfl
@[simp] lemma Atom.rename_args (h : ℕ → ℕ) (α : Atom) : (α.rename h).args = α.args.map h := rfl

lemma Atom.ext' {α β : Atom} (h1 : α.rel = β.rel) (h2 : α.args = β.args) : α = β := by
  cases α; cases β; simp_all

@[simp] lemma Atom.rename_id' (α : Atom) : α.rename (fun x => x) = α := by
  cases α; simp [Atom.rename]

lemma Atom.rename_rename (g h : ℕ → ℕ) (α : Atom) :
    (α.rename h).rename g = α.rename (fun x => g (h x)) := by
  cases α; simp [Atom.rename, List.map_map, Function.comp_def]

lemma Atom.rename_congr {g h : ℕ → ℕ} {α : Atom} (hgh : ∀ x ∈ α.args, g x = h x) :
    α.rename g = α.rename h := by
  cases α; simp only [Atom.rename, Atom.mk.injEq, true_and]; exact List.map_congr_left hgh

@[simp] lemma Atom.symbol_rename (h : ℕ → ℕ) (α : Atom) : (α.rename h).symbol = α.symbol := by
  simp [Atom.symbol]

lemma Atom.rename_injective_of_injective {h : ℕ → ℕ} (hh : Function.Injective h) :
    Function.Injective (Atom.rename h) := by
  intro α β e
  cases α; cases β
  simp only [Atom.rename, Atom.mk.injEq] at e
  exact Atom.ext' e.1 (List.map_injective_iff.2 hh e.2)

lemma list_map_injOn {h : ℕ → ℕ} {S : Set ℕ} (hh : Set.InjOn h S) :
    ∀ a b : List ℕ, (∀ x ∈ a, x ∈ S) → (∀ x ∈ b, x ∈ S) → a.map h = b.map h → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => by simp at e
  | _ :: _, [], _, _, e => by simp at e
  | x :: a, y :: b, hα, hβ, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    have hxy : x = y := hh (hα x (by simp)) (hβ y (by simp)) e.1
    rw [hxy, list_map_injOn hh a b (fun z hz => hα z (by simp [hz]))
      (fun z hz => hβ z (by simp [hz])) e.2]

lemma Atom.rename_eq_of_injOn {h : ℕ → ℕ} {S : Set ℕ} (hh : Set.InjOn h S) {α β : Atom}
    (hα : ∀ x ∈ α.args, x ∈ S) (hβ : ∀ x ∈ β.args, x ∈ S) (e : α.rename h = β.rename h) :
    α = β := by
  have e1 := congrArg Atom.rel e
  have e2 := congrArg Atom.args e
  simp only [Atom.rename_rel, Atom.rename_args] at e1 e2
  exact Atom.ext' e1 (list_map_injOn hh _ _ hα hβ e2)

/-! ### Lists fixed by a map -/

lemma map_eq_self_iff {f : ℕ → ℕ} {l : List ℕ} : l.map f = l ↔ ∀ x ∈ l, f x = x := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-! ### Active domain -/

lemma mem_adom {I : Finset Atom} {v : ℕ} : v ∈ adom I ↔ ∃ f ∈ I, v ∈ f.args := by
  simp [adom]

lemma adom_mono {I J : Finset Atom} (h : I ⊆ J) : adom I ⊆ adom J := by
  intro v hv
  obtain ⟨f, hf, hv⟩ := mem_adom.1 hv
  exact mem_adom.2 ⟨f, h hf, hv⟩

lemma adom_image_rename (h : ℕ → ℕ) (I : Finset Atom) :
    adom (I.image (Atom.rename h)) = (adom I).image h := by
  ext v
  rw [mem_adom, mem_image]
  constructor
  · rintro ⟨g, hg, hv⟩
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hg
    rw [Atom.rename_args, List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨u, mem_adom.2 ⟨f, hf, hu⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨f, hf, hu⟩ := mem_adom.1 hu
    exact ⟨_, mem_image_of_mem _ hf, by rw [Atom.rename_args]; exact List.mem_map_of_mem hu⟩

/-! ### Homomorphisms -/

lemma IsHom.comp {e₁ e₂ e₃ : Ex} {h g : ℕ → ℕ} (hh : IsHom e₁ e₂ h) (hg : IsHom e₂ e₃ g) :
    IsHom e₁ e₃ (fun x => g (h x)) := by
  refine ⟨?_, fun f hf => ?_⟩
  · rw [← hg.1, ← hh.1, List.map_map]; rfl
  · rw [← Atom.rename_rename]; exact hg.2 _ (hh.2 f hf)

lemma HomTo.trans {e₁ e₂ e₃ : Ex} (h₁ : HomTo e₁ e₂) (h₂ : HomTo e₂ e₃) : HomTo e₁ e₃ := by
  obtain ⟨h, hh⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨_, hh.comp hg⟩

lemma IsHom.id_of_subset {I J : Finset Atom} {a : List ℕ} (h : I ⊆ J) :
    IsHom (I, a) (J, a) (fun x => x) :=
  ⟨by simp, fun f hf => by simpa using h hf⟩

lemma IsHom.fix_tuple {e e' : Ex} {h : ℕ → ℕ} (hh : IsHom e e' h) (heq : e.2 = e'.2) :
    ∀ x ∈ e.2, h x = x := by
  have := hh.1
  rw [← heq] at this
  exact map_eq_self_iff.1 this

lemma IsHom.mapsTo_adom {e e' : Ex} {h : ℕ → ℕ} (hh : IsHom e e' h) :
    ∀ v ∈ adom e.1, h v ∈ adom e'.1 := by
  intro v hv
  obtain ⟨f, hf, hv⟩ := mem_adom.1 hv
  exact mem_adom.2 ⟨_, hh.2 f hf, by simp only [Atom.rename_args]; exact List.mem_map_of_mem hv⟩

lemma IsHom.congr {e e' : Ex} {h g : ℕ → ℕ} (hh : IsHom e e' h)
    (hgh : ∀ x, (x ∈ adom e.1 ∨ x ∈ e.2) → g x = h x) : IsHom e e' g := by
  refine ⟨?_, fun f hf => ?_⟩
  · rw [← hh.1]; exact List.map_congr_left fun x hx => hgh x (.inr hx)
  · rw [Atom.rename_congr (g := g) (h := h) fun x hx => hgh x (.inl (mem_adom.2 ⟨f, hf, hx⟩))]
    exact hh.2 f hf

lemma answers_iff_homTo {q : CQ} {I : Finset Atom} {a : List ℕ} :
    Answers q I a ↔ HomTo q.canonical (I, a) := by
  simp [Answers, HomTo, IsHom, CQ.canonical]

/-- Answers are reflected along homomorphisms of canonical examples. -/
lemma Answers.of_homTo {q p : CQ} (hqp : HomTo q.canonical p.canonical) {I : Finset Atom}
    {a : List ℕ} (h : Answers p I a) : Answers q I a :=
  answers_iff_homTo.2 (hqp.trans (answers_iff_homTo.1 h))

/-! ### Extending finite injections to permutations -/

theorem exists_perm_extend (S : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f S) :
    ∃ σ : Equiv.Perm ℕ, ∀ x ∈ S, σ x = f x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert a S haS ih =>
    obtain ⟨σ, hσ⟩ := ih (hf.mono (by simp))
    refine ⟨σ.trans (Equiv.swap (σ a) (f a)), ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simp
    · have h1 : σ x ≠ σ a := fun e => haS (σ.injective e ▸ hx)
      have h2 : f x ≠ f a := fun e =>
        haS ((hf (by simp [hx]) (by simp) e) ▸ hx)
      simp only [Equiv.trans_apply, hσ x hx]
      rw [hσ x hx] at h1
      exact Equiv.swap_apply_of_ne_of_ne h1 h2

/-! ### Cores -/

/-- Cores always exist: take a subinstance of minimal size that admits a homomorphism. -/
theorem exists_core (q : CQ) : ∃ C, IsCoreOf C q := by
  classical
  let P : ℕ → Prop := fun n => ∃ C : Finset Atom, C ⊆ q.body.toFinset ∧
    HomTo q.canonical (C, q.head) ∧ C.card = n
  have hP : ∃ n, P n := ⟨_, q.body.toFinset, subset_rfl,
    ⟨fun x => x, IsHom.id_of_subset subset_rfl⟩, rfl⟩
  obtain ⟨C, hCsub, hhom, hcard⟩ := Nat.find_spec hP
  have hmin : ∀ D : Finset Atom, D ⊆ q.body.toFinset → HomTo q.canonical (D, q.head) →
      C.card ≤ D.card := fun D hD hDh => by
    rw [hcard]; exact Nat.find_min' hP ⟨D, hD, hDh, rfl⟩
  refine ⟨C, hCsub, ?_, hhom, ⟨fun x => x, IsHom.id_of_subset hCsub⟩⟩
  intro h hh v hv
  by_contra hne
  push Not at hne
  let D := C.image (Atom.rename h)
  have hDC : D ⊆ C := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hf
    exact hh.2 g hg
  have hDhom : HomTo q.canonical (D, q.head) := by
    obtain ⟨g, hg⟩ := hhom
    refine ⟨fun x => h (g x), ?_, fun f hf => ?_⟩
    · have := (hg.comp hh).1
      simpa using this
    · rw [← Atom.rename_rename]
      exact mem_image_of_mem _ (hg.2 f hf)
  have hle := hmin D (hDC.trans hCsub) hDhom
  have hDeq : D = C := eq_of_subset_of_card_le hDC hle
  have : v ∈ adom D := by rw [hDeq]; exact hv
  rw [adom_image_rename] at this
  obtain ⟨u, hu, rfl⟩ := mem_image.1 this
  exact hne u hu rfl

/-- The adom of a core contains the answer variables of a safe query. -/
lemma IsCoreOf.head_subset_adom {C : Finset Atom} {q : CQ} (hC : IsCoreOf C q)
    (hsafe : ∀ x ∈ q.head, ∃ α ∈ q.body, x ∈ α.args) : ∀ x ∈ q.head, x ∈ adom C := by
  intro x hx
  obtain ⟨g, hg⟩ := hC.2.2.1
  obtain ⟨α, hα, hxα⟩ := hsafe x hx
  have hgx : g x = x := hg.fix_tuple rfl x hx
  have := hg.mapsTo_adom x (mem_adom.2 ⟨α, by simpa [CQ.canonical] using hα, hxα⟩)
  rwa [hgx] at this

/-- Two cores of the same query are isomorphic by a permutation fixing the answer variables. -/
theorem core_iso {C D : Finset Atom} {q : CQ} (hC : IsCoreOf C q) (hD : IsCoreOf D q) :
    ∃ σ : Equiv.Perm ℕ, (∀ x ∈ q.head, σ x = x) ∧ C.image (Atom.rename σ) = D := by
  classical
  obtain ⟨f, hf⟩ := hC.2.2.2.trans hD.2.2.1
  obtain ⟨g, hg⟩ := hD.2.2.2.trans hC.2.2.1
  -- `g ∘ f` is an endomorphism of the core `C`, hence bijective on `adom C`
  have hgf := hf.comp hg
  have hfg := hg.comp hf
  have hsurjC := hC.2.1 _ hgf
  have hsurjD := hD.2.1 _ hfg
  have hmapsC : Set.MapsTo (fun x => g (f x)) (adom C : Set ℕ) (adom C : Set ℕ) :=
    fun v hv => hgf.mapsTo_adom v hv
  have hinjC : Set.InjOn (fun x => g (f x)) (adom C : Set ℕ) :=
    Finset.injOn_of_surjOn_of_card_le _ hmapsC
      (fun v hv => by obtain ⟨u, hu, e⟩ := hsurjC v hv; exact ⟨u, hu, e⟩) le_rfl
  have hinjf : Set.InjOn f (adom C : Set ℕ) := fun u hu u' hu' e =>
    hinjC hu hu' (by simp only [e])
  have hmapsD : Set.MapsTo (fun x => f (g x)) (adom D : Set ℕ) (adom D : Set ℕ) :=
    fun v hv => hfg.mapsTo_adom v hv
  have hinjD : Set.InjOn (fun x => f (g x)) (adom D : Set ℕ) :=
    Finset.injOn_of_surjOn_of_card_le _ hmapsD
      (fun v hv => by obtain ⟨u, hu, e⟩ := hsurjD v hv; exact ⟨u, hu, e⟩) le_rfl
  have hinjg : Set.InjOn g (adom D : Set ℕ) := fun u hu u' hu' e =>
    hinjD hu hu' (by simp only [e])
  -- cardinalities
  have himf : C.image (Atom.rename f) ⊆ D := by
    intro a ha; obtain ⟨b, hb, rfl⟩ := mem_image.1 ha; exact hf.2 b hb
  have himg : D.image (Atom.rename g) ⊆ C := by
    intro a ha; obtain ⟨b, hb, rfl⟩ := mem_image.1 ha; exact hg.2 b hb
  have hcardf : (C.image (Atom.rename f)).card = C.card := by
    apply card_image_of_injOn
    intro a ha b hb e
    exact Atom.rename_eq_of_injOn hinjf (fun x hx => mem_adom.2 ⟨a, ha, hx⟩)
      (fun x hx => mem_adom.2 ⟨b, hb, hx⟩) e
  have hcardg : (D.image (Atom.rename g)).card = D.card := by
    apply card_image_of_injOn
    intro a ha b hb e
    exact Atom.rename_eq_of_injOn hinjg (fun x hx => mem_adom.2 ⟨a, ha, hx⟩)
      (fun x hx => mem_adom.2 ⟨b, hb, hx⟩) e
  have hfD : C.image (Atom.rename f) = D := by
    apply eq_of_subset_of_card_le himf
    rw [hcardf]
    have := card_le_card himg
    omega
  -- extend `f` on `adom C`, and the identity on the remaining answer variables
  have hffix : ∀ x ∈ q.head, f x = x := hf.fix_tuple rfl
  have hgfix : ∀ x ∈ q.head, g x = x := hg.fix_tuple rfl
  let f₀ : ℕ → ℕ := fun x => if x ∈ adom C then f x else x
  have hinj0 : Set.InjOn f₀ ((adom C ∪ q.head.toFinset : Finset ℕ) : Set ℕ) := by
    intro u hu u' hu' e
    simp only [coe_union, Set.mem_union, mem_coe, List.coe_toFinset, Set.mem_ofPred_eq] at hu hu'
    simp only [f₀] at e
    by_cases h1 : u ∈ adom C <;> by_cases h2 : u' ∈ adom C <;> simp only [h1, h2, ite_true,
      ite_false] at e
    · exact hinjf h1 h2 e
    · exfalso
      have hu'h : u' ∈ q.head := hu'.resolve_left h2
      have : f u ∈ adom D := hf.mapsTo_adom u h1
      rw [e] at this
      have := hg.mapsTo_adom u' this
      rw [hgfix u' hu'h] at this
      exact h2 this
    · exfalso
      have huh : u ∈ q.head := hu.resolve_left h1
      have : f u' ∈ adom D := hf.mapsTo_adom u' h2
      rw [← e] at this
      have := hg.mapsTo_adom u this
      rw [hgfix u huh] at this
      exact h1 this
    · exact e
  obtain ⟨σ, hσ⟩ := exists_perm_extend _ f₀ hinj0
  refine ⟨σ, fun x hx => ?_, ?_⟩
  · rw [hσ x (by simp [hx])]
    simp only [f₀]
    split_ifs
    · exact hffix x hx
    · rfl
  · rw [← hfD]
    apply Finset.image_congr
    intro a ha
    apply Atom.rename_congr
    intro x hx
    have hxC : x ∈ adom C := mem_adom.2 ⟨a, ha, hx⟩
    rw [hσ x (by simp [hxC])]
    simp [f₀, hxC]

/-! ### Values of the edit distance -/

/-- The size of the symmetric difference `C₁ ⊕ ρ(C₂)`. -/
def val (C₁ C₂ : Finset Atom) (ρ : ℕ → ℕ) : ℕ :=
  ((C₁ \ C₂.image (Atom.rename ρ)) ∪ (C₂.image (Atom.rename ρ) \ C₁)).card

lemma mem_editDistValues {q₁ q₂ : CQ} {n : ℕ} :
    n ∈ editDistValues q₁ q₂ ↔ ∃ (C₁ C₂ : Finset Atom) (ρ : Equiv.Perm ℕ),
      IsCoreOf C₁ q₁ ∧ IsCoreOf C₂ q₂ ∧ q₂.head.map ρ = q₁.head ∧ n = val C₁ C₂ ρ :=
  Iff.rfl

lemma image_rename_perm_symm (σ : Equiv.Perm ℕ) (X : Finset Atom) :
    (X.image (Atom.rename σ)).image (Atom.rename σ.symm) = X := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := X)]
  apply Finset.image_congr
  intro a _
  simp [Function.comp_def, Atom.rename_rename]

/-- Applying a permutation to both sides does not change the size of a symmetric difference. -/
lemma card_symmDiff_image (σ : Equiv.Perm ℕ) (X Y : Finset Atom) :
    ((X.image (Atom.rename σ) \ Y.image (Atom.rename σ)) ∪
      (Y.image (Atom.rename σ) \ X.image (Atom.rename σ))).card = ((X \ Y) ∪ (Y \ X)).card := by
  have hinj := Atom.rename_injective_of_injective σ.injective
  rw [← Finset.image_sdiff _ _ hinj, ← Finset.image_sdiff _ _ hinj, ← Finset.image_union,
    Finset.card_image_of_injective _ hinj]

lemma val_comp (C₁ C₂ : Finset Atom) (τ ρ : Equiv.Perm ℕ) :
    val (C₁.image (Atom.rename τ)) C₂ ρ = val C₁ C₂ (τ.symm ∘ ρ) := by
  unfold val
  have h : C₂.image (Atom.rename ρ) =
      (C₂.image (Atom.rename (τ.symm ∘ ρ))).image (Atom.rename τ) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _
    simp [Function.comp_def, Atom.rename_rename]
  rw [h, card_symmDiff_image]

lemma val_comp_right (C₁ C₂ : Finset Atom) (τ : Equiv.Perm ℕ) (ρ : ℕ → ℕ) :
    val C₁ (C₂.image (Atom.rename τ)) ρ = val C₁ C₂ (ρ ∘ τ) := by
  unfold val
  rw [Finset.image_image]
  congr 3 <;> (apply Finset.image_congr; intro a _; simp [Function.comp_def, Atom.rename_rename])

/-- With fixed cores, the values of the edit distance are those of all admissible renamings. -/
theorem editDistValues_eq {q₁ q₂ : CQ} {C₁ C₂ : Finset Atom} (hC₁ : IsCoreOf C₁ q₁)
    (hC₂ : IsCoreOf C₂ q₂) :
    editDistValues q₁ q₂ =
      {n | ∃ ρ : Equiv.Perm ℕ, q₂.head.map ρ = q₁.head ∧ n = val C₁ C₂ ρ} := by
  ext n
  constructor
  · rintro ⟨C₁', C₂', ρ, hC₁', hC₂', hρ, rfl⟩
    obtain ⟨τ₁, hτ₁, rfl⟩ := core_iso hC₁ hC₁'
    obtain ⟨τ₂, hτ₂, rfl⟩ := core_iso hC₂ hC₂'
    refine ⟨τ₂.trans (ρ.trans τ₁.symm), ?_, ?_⟩
    · have h2 : q₂.head.map τ₂ = q₂.head := map_eq_self_iff.2 hτ₂
      have h1 : q₁.head.map τ₁.symm = q₁.head := map_eq_self_iff.2 fun x hx => by
        rw [Equiv.symm_apply_eq]; exact (hτ₁ x hx).symm
      have : q₂.head.map (τ₂.trans (ρ.trans τ₁.symm)) =
          ((q₂.head.map τ₂).map ρ).map τ₁.symm := by
        simp [List.map_map, Function.comp_def]
      rw [this, h2, hρ, h1]
    · change val _ _ _ = _
      rw [val_comp, val_comp_right]
      rfl
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨C₁, C₂, ρ, hC₁, hC₂, hρ, rfl⟩

end Problem
