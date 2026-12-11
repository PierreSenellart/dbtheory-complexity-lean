import Proof.HardCore

/-!
# The gadget computes SAT-UNSAT

The combinatorial heart of the DP-hardness reduction: for the two queries of the gadget
(named through arbitrary injective namings), the edit distance is at most `|Δ|` iff the first
formula is satisfiable and the second is not.
-/

open Problem FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace EDHard

variable {A : Type} [Language.satPair.Structure A] [Fintype A]

open Classical in
/-- The atoms of `q₁`. -/
noncomputable def F1 (A : Type) [Language.satPair.Structure A] [Fintype A] : Finset (AF A) :=
  Finset.univ.filter fun F => Valid F ∧ InQ1 F.1

open Classical in
/-- The atoms of `q₂`. -/
noncomputable def F2 (A : Type) [Language.satPair.Structure A] [Fintype A] : Finset (AF A) :=
  Finset.univ.filter fun F => Valid F ∧ InQ2 F.1

open Classical in
/-- The atoms of `Δ`. -/
noncomputable def Fd (A : Type) [Language.satPair.Structure A] [Fintype A] : Finset (AF A) :=
  Finset.univ.filter fun F => Valid F ∧ IsDelta F.1

open Classical in
/-- The atoms of `q₂` outside `Δ`, equivalently of `q₁` outside the query atoms of `φ`. -/
noncomputable def Fm (A : Type) [Language.satPair.Structure A] [Fintype A] : Finset (AF A) :=
  Finset.univ.filter fun F => Valid F ∧ InQ1 F.1 ∧ ¬IsQ true F.1

open Classical in
/-- The atoms of `q₁` on side `σ`. -/
noncomputable def F1s (A : Type) [Language.satPair.Structure A] [Fintype A] (σ : Bool) :
    Finset (AF A) :=
  (F1 A).filter fun F => sideS (symOf F).1 = some σ

open Classical in
/-- The database atoms of side `σ`. -/
noncomputable def FD (A : Type) [Language.satPair.Structure A] [Fintype A] (σ : Bool) :
    Finset (AF A) :=
  Finset.univ.filter fun F => Valid F ∧ IsD σ F.1

theorem mem_F1 {F : AF A} : F ∈ F1 A ↔ Valid F ∧ InQ1 F.1 := by simp [F1]
theorem mem_F2 {F : AF A} : F ∈ F2 A ↔ Valid F ∧ InQ2 F.1 := by simp [F2]
theorem mem_Fd {F : AF A} : F ∈ Fd A ↔ Valid F ∧ IsDelta F.1 := by simp [Fd]
theorem mem_Fm {F : AF A} : F ∈ Fm A ↔ Valid F ∧ InQ1 F.1 ∧ ¬IsQ true F.1 := by simp [Fm]
theorem mem_F1s {F : AF A} {σ : Bool} :
    F ∈ F1s A σ ↔ (Valid F ∧ InQ1 F.1) ∧ sideS (symOf F).1 = some σ := by simp [F1s, F1]
theorem mem_FD {F : AF A} {σ : Bool} : F ∈ FD A σ ↔ Valid F ∧ IsD σ F.1 := by simp [FD]

theorem F1_valid : ∀ F ∈ F1 A, Valid F := fun _ h => (mem_F1.mp h).1
theorem F2_valid : ∀ F ∈ F2 A, Valid F := fun _ h => (mem_F2.mp h).1
theorem Fd_valid : ∀ F ∈ Fd A, Valid F := fun _ h => (mem_Fd.mp h).1
theorem Fm_valid : ∀ F ∈ Fm A, Valid F := fun _ h => (mem_Fm.mp h).1

theorem kind_m (k : AK) : (InQ2 k ∧ ¬IsDelta k) ↔ (InQ1 k ∧ ¬IsQ true k) := by
  cases k <;> simp [InQ1, InQ2, IsDelta, IsQ]

theorem Fm_eq : Fm A = (F2 A).filter fun F => ¬IsDelta F.1 := by
  ext F
  simp only [mem_Fm, Finset.mem_filter, mem_F2]
  rw [and_assoc, ← kind_m]

theorem md_mem_F1 (σ s : Bool) (y : A) : (.md σ s, y, y) ∈ F1 A := by
  simp [mem_F1, Valid, InQ1]
theorem md_mem_F2 (σ s : Bool) (y : A) : (.md σ s, y, y) ∈ F2 A := by
  simp [mem_F2, Valid, InQ2]
theorem md_mem_Fm (σ s : Bool) (y : A) : (.md σ s, y, y) ∈ Fm A := by
  simp [mem_Fm, Valid, InQ1, IsQ]
theorem nu_mem_F2 (c : A) : (.nu, c, c) ∈ F2 A := by simp [mem_F2, Valid, InQ2]
theorem nv_mem_F2 (c : A) : (.nv, c, c) ∈ F2 A := by simp [mem_F2, Valid, InQ2]
theorem selQ_mem_F1 (σ : Bool) (c : A) : (.selQ σ, c, c) ∈ F1 A := by
  simp [mem_F1, Valid, InQ1]
theorem kQ_mem_F1 (σ : Bool) (c x : A) : (.kQ σ, c, x) ∈ F1 A := by
  simp [mem_F1, Valid, InQ1]
theorem selQ_mem_Fm (c : A) : (.selQ false, c, c) ∈ Fm A := by
  simp [mem_Fm, Valid, InQ1, IsQ]
theorem kQ_mem_Fm (c x : A) : (.kQ false, c, x) ∈ Fm A := by
  simp [mem_Fm, Valid, InQ1, IsQ]
theorem selQ_mem_F2 (c : A) : (.selQ false, c, c) ∈ F2 A := by
  simp [mem_F2, Valid, InQ2]
theorem kQ_mem_F2 (c x : A) : (.kQ false, c, x) ∈ F2 A := by
  simp [mem_F2, Valid, InQ2]

theorem args_Fm {F : AF A} (hF : F ∈ Fm A) {w : GV A} (hw : w ∈ argsOf F) :
    IsDV w ∨ IsQV false w := by
  obtain ⟨-, h1, h2⟩ := mem_Fm.mp hF
  rcases args_cases hw with h | ⟨σ, hq, hw'⟩ | ⟨hd, hw'⟩
  · exact Or.inl h
  · cases σ
    · exact Or.inr hw'
    · exact absurd hq h2
  · obtain ⟨k, a, b⟩ := F
    cases k <;> simp_all [InQ1, IsDelta]

theorem args_F2 {F : AF A} (hF : F ∈ F2 A) {w : GV A} (hw : w ∈ argsOf F) :
    IsDV w ∨ IsQV false w := by
  obtain ⟨-, h1⟩ := mem_F2.mp hF
  rcases args_cases hw with h | ⟨σ, hq, hw'⟩ | ⟨hd, hw'⟩
  · exact Or.inl h
  · obtain ⟨k, a, b⟩ := F
    cases σ
    · exact Or.inr hw'
    · cases k <;> simp_all [InQ2, IsQ]
  · exact Or.inr hw'

theorem args_D {F : AF A} {σ : Bool} (hF : IsD σ F.1) {w : GV A} (hw : w ∈ argsOf F) :
    IsDV w := by
  rcases args_cases hw with h | ⟨σ', hq, -⟩ | ⟨hd, -⟩
  · exact h
  · obtain ⟨k, a, b⟩ := F
    cases k <;> simp_all [IsD, IsQ]
  · obtain ⟨k, a, b⟩ := F
    cases k <;> simp_all [IsD, IsDelta]

theorem mapInst_image (ρ : ℕ → ℕ) (e : GV A → ℕ) (t : GS A → ℕ) (X : Finset (AF A)) :
    mapInst ρ (X.image (enc e t)) = X.image (enc (ρ ∘ e) t) := by
  simp only [mapInst, Finset.image_image]
  refine Finset.image_congr fun F _ => ?_
  simp [enc, List.map_map]

/-- A homomorphism into a subset of an image is a homomorphism into the image. -/
theorem hom_sub {h : ℕ → ℕ} {X Y : Finset (AF A)} {e : GV A → ℕ} {t : GS A → ℕ}
    {C : DBInstance} (hC : C ⊆ Y.image (enc e t)) (H : ∀ f ∈ X.image (enc e t), (f.1, f.2.map h) ∈ C) :
    ∀ f ∈ X.image (enc e t), (f.1, f.2.map h) ∈ Y.image (enc e t) :=
  fun f hf => hC (H f hf)

/-- Subsets of an image are images of subsets. -/
theorem eq_image_of_sub {Y : Finset (AF A)} {e : GV A → ℕ} {t : GS A → ℕ} {C : DBInstance}
    (hC : C ⊆ Y.image (enc e t)) :
    C = (Y.filter fun F => enc e t F ∈ C).image (enc e t) := by
  classical
  ext f
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · intro hf
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp (hC hf)
    exact ⟨F, ⟨hF, hf⟩, rfl⟩
  · rintro ⟨F, ⟨-, hF⟩, rfl⟩
    exact hF

variable {e₁ e₂ : GV A → ℕ} {t : GS A → ℕ}

theorem map_fixed {h : ℕ → ℕ} {e : GV A → ℕ} {F : AF A}
    (H : ∀ w ∈ argsOf F, h (e w) = e w) : (enc e t F).2.map h = (enc e t F).2 := by
  simp only [enc, List.map_map]
  exact List.map_congr_left fun w hw => H w hw

theorem symOf_not_delta {F : AF A} (hF : InQ1 F.1) (c : A) :
    symOf F ≠ (.nu, c) ∧ symOf F ≠ (.nv, c) := by
  obtain ⟨k, a, b⟩ := F
  cases k <;> simp_all [InQ1, symOf, symK]

theorem sideS_of_D {F : AF A} {σ : Bool} (h : IsD σ F.1) : sideS (symOf F).1 = some σ := by
  obtain ⟨k, a, b⟩ := F
  cases k <;> simp_all [IsD, symOf, symK, sideS]

theorem Fm_side_true {F : AF A} (hF : F ∈ Fm A) (hs : sideS (symOf F).1 = some true) :
    IsD true F.1 := by
  obtain ⟨-, h1, h2⟩ := mem_Fm.mp hF
  obtain ⟨k, a, b⟩ := F
  cases k <;> simp_all [InQ1, IsQ, IsD, symOf, symK, sideS]

theorem F1s_false_eq : F1s A false = (Fm A).filter fun F => sideS (symOf F).1 = some false := by
  ext ⟨k, a, b⟩
  simp only [mem_F1s, Finset.mem_filter, mem_Fm]
  cases k <;> simp [InQ1, IsQ, symOf, symK, sideS]

theorem FD_eq : FD A true = (Fm A).filter fun F => sideS (symOf F).1 = some true := by
  ext ⟨k, a, b⟩
  simp only [mem_FD, Finset.mem_filter, mem_Fm]
  cases k <;> simp [InQ1, IsQ, IsD, symOf, symK, sideS]

theorem FD_sub_Fm (σ : Bool) : FD A σ ⊆ Fm A := by
  intro ⟨k, a, b⟩ hF
  obtain ⟨hv, hd⟩ := mem_FD.mp hF
  refine mem_Fm.mpr ⟨hv, ?_, ?_⟩ <;> cases k <;> simp_all [IsD, InQ1, IsQ]

theorem FD_sub_F1 (σ : Bool) : FD A σ ⊆ F1 A := by
  intro F hF
  exact (mem_Fm.mp (FD_sub_Fm σ hF)).1 |> fun hv => mem_F1.mpr ⟨hv, (mem_Fm.mp (FD_sub_Fm σ hF)).2.1⟩

theorem not_QV_true {w : GV A} (h : IsDV w ∨ IsQV false w) : ¬IsQV true w := by
  obtain ⟨k, y⟩ := w
  rcases h with ⟨σ, s, hk⟩ | hk <;> cases k <;> simp_all [IsQV]

theorem not_QV_of_DV {w : GV A} (h : IsDV w) (σ : Bool) : ¬IsQV σ w := by
  obtain ⟨k, y⟩ := w
  obtain ⟨σ', s, hk⟩ := h
  cases k <;> simp_all [IsQV]

theorem side_some_of_InQ1 {F : AF A} (h : InQ1 F.1) : ∃ σ, sideS (symOf F).1 = some σ := by
  obtain ⟨k, a, b⟩ := F
  cases k <;> simp_all [InQ1, symOf, symK, sideS]

theorem PS_enc {e : GV A → ℕ} (ht : Function.Injective t) (σ : Bool) (F : AF A) :
    (∃ g : GS A, sideS g.1 = some σ ∧ t g = (enc e t F).1) ↔ sideS (symOf F).1 = some σ := by
  constructor
  · rintro ⟨g, hg, hgt⟩
    rwa [ht hgt] at hg
  · intro h
    exact ⟨symOf F, h, rfl⟩

section Main

variable [Nonempty A]

/-- Database variables are fixed by a homomorphism from atoms containing all markers. -/
theorem fixes_DV {e : GV A → ℕ} (he : Function.Injective e) (ht : Function.Injective t)
    {h : ℕ → ℕ} {X Y : Finset (AF A)}
    (H : ∀ f ∈ X.image (enc e t), (f.1, f.2.map h) ∈ Y.image (enc e t))
    (hmd : ∀ σ s y, (.md σ s, y, y) ∈ X) {w : GV A} (hw : IsDV w) : h (e w) = e w := by
  obtain ⟨k, y⟩ := w
  obtain ⟨σ, s, hk⟩ := hw
  simp only at hk
  subst hk
  exact fix_md he ht H (hmd σ s y)

theorem fixes_F2 {e : GV A → ℕ} (he : Function.Injective e) (ht : Function.Injective t)
    {h : ℕ → ℕ} {Y : Finset (AF A)}
    (H : ∀ f ∈ (F2 A).image (enc e t), (f.1, f.2.map h) ∈ Y.image (enc e t)) {F : AF A}
    (hF : F ∈ F2 A) : ∀ w ∈ argsOf F, h (e w) = e w := by
  intro w hw
  rcases args_F2 hF hw with hd | hq
  · exact fixes_DV he ht H md_mem_F2 hd
  · obtain ⟨k, y⟩ := w
    rcases hq with hq | hq <;> simp only at hq <;> subst hq
    · exact fix_nu he ht H (nu_mem_F2 y)
    · exact fix_nv he ht H (nv_mem_F2 y)

theorem core_F2 {e : GV A → ℕ} (he : Function.Injective e) (ht : Function.Injective t) :
    IsCoreExample ((F2 A).image (enc e t)) [] := by
  refine isCore_of_fix fun h hh n hn => ?_
  obtain ⟨F, hF, w, hw, rfl⟩ := mem_adom_image.mp hn
  exact fixes_F2 he ht hh.1 hF w hw

theorem core_Fm {e : GV A → ℕ} (he : Function.Injective e) (ht : Function.Injective t)
    (hψ : ¬SatSide A false) : IsCoreExample ((Fm A).image (enc e t)) [] := by
  refine isCore_of_fix fun h hh n hn => ?_
  have H := hh.1
  obtain ⟨F, hF, w, hw, rfl⟩ := mem_adom_image.mp hn
  rcases args_Fm hF hw with hd | hq
  · exact fixes_DV he ht H md_mem_Fm hd
  · by_contra hne
    exact hψ (sat_of_not_fixed he ht Fm_valid H selQ_mem_Fm kQ_mem_Fm ⟨w, hq, hne⟩)

theorem homTo_F1_Fm {e : GV A → ℕ} (he : Function.Injective e) (hφ : SatSide A true) :
    HomTo ((F1 A).image (enc e t)) [] ((Fm A).image (enc e t)) [] := by
  obtain ⟨g, hg1, -, hg3⟩ := exists_satMap hφ
  refine ⟨liftN e g, isHom_liftN he fun F hF => ?_⟩
  obtain ⟨hv, hq1⟩ := mem_F1.mp hF
  by_cases hq : IsQ true F.1
  · obtain ⟨G, hGv, hGd, hs, ha⟩ := hg3 F hv hq
    exact ⟨G, FD_sub_Fm true (mem_FD.mpr ⟨hGv, hGd⟩), hs, ha⟩
  · have hFm : F ∈ Fm A := mem_Fm.mpr ⟨hv, hq1, hq⟩
    refine ⟨F, hFm, rfl, ?_⟩
    conv_lhs => rw [← List.map_id (argsOf F)]
    exact List.map_congr_left fun w hw => (hg1 w (not_QV_true (args_Fm hFm hw))).symm

theorem homTo_sub {C I : DBInstance} (h : C ⊆ I) : HomTo C [] I [] :=
  ⟨id, fun f hf => by simpa using h hf, rfl⟩

theorem Fm_sub_F1 : Fm A ⊆ F1 A := fun F hF =>
  mem_F1.mpr ⟨(mem_Fm.mp hF).1, (mem_Fm.mp hF).2.1⟩

theorem Fm_sub_F2 : Fm A ⊆ F2 A := by
  intro F hF
  rw [Fm_eq] at hF
  exact (Finset.mem_filter.mp hF).1

theorem Fd_sub_F2 : Fd A ⊆ F2 A := fun F hF => by
  obtain ⟨hv, hd⟩ := mem_Fd.mp hF
  refine mem_F2.mpr ⟨hv, ?_⟩
  obtain ⟨k, a, b⟩ := F
  cases k <;> simp_all [IsDelta, InQ2]

/-- **Yes direction**: if the first formula is satisfiable and the second is not, the
edit distance is at most `|Δ|`. -/
theorem yes_dir (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    (ht : Function.Injective t) (hφ : SatSide A true) (hψ : ¬SatSide A false) :
    ∃ C₁ C₂ : DBInstance, ∃ ρ : Equiv.Perm ℕ,
      IsCoreOf C₁ ((F1 A).image (enc e₁ t)) [] ∧ IsCoreOf C₂ ((F2 A).image (enc e₂ t)) [] ∧
      ([] : List ℕ).map ρ = [] ∧ (symmDiff C₁ (mapInst ρ C₂)).card ≤ (Fd A).card := by
  obtain ⟨ρ, hρ⟩ := Spec.exists_perm_comp he₂ he₁
  refine ⟨(Fm A).image (enc e₁ t), (F2 A).image (enc e₂ t), ρ,
    ⟨Finset.image_subset_image Fm_sub_F1, core_Fm he₁ ht hψ, homTo_F1_Fm he₁ hφ,
      homTo_sub (Finset.image_subset_image Fm_sub_F1)⟩,
    ⟨subset_refl _, core_F2 he₂ ht, homTo_sub (subset_refl _), homTo_sub (subset_refl _)⟩,
    rfl, ?_⟩
  have hcomp : (⇑ρ ∘ e₂) = e₁ := funext hρ
  rw [mapInst_image, hcomp]
  refine (Finset.card_le_card (t := (Fd A).image (enc e₁ t)) ?_).trans Finset.card_image_le
  intro f hf
  rw [symmDiff_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hf
  rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd (Finset.image_subset_image Fm_sub_F2 h1) h2
  · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp h1
    refine Finset.mem_image_of_mem _ (mem_Fd.mpr ⟨(mem_F2.mp hG).1, ?_⟩)
    by_contra hd
    rw [Fm_eq] at h2
    exact h2 (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hG, hd⟩))

theorem F1s_sub_F1 (σ : Bool) : F1s A σ ⊆ F1 A := fun F hF =>
  mem_F1.mpr (mem_F1s.mp hF).1

theorem Fm_D {F : AF A} (hF : F ∈ Fm A) (hq : ¬IsQ false F.1) : ∃ σ, IsD σ F.1 := by
  obtain ⟨-, h1, h2⟩ := mem_Fm.mp hF
  obtain ⟨k, a, b⟩ := F
  cases k with
  | selQ σ => cases σ <;> simp_all [IsQ]
  | kQ σ => cases σ <;> simp_all [IsQ]
  | selD σ s => exact ⟨σ, rfl⟩
  | kD σ s b => exact ⟨σ, rfl⟩
  | md σ s => exact ⟨σ, rfl⟩
  | nu => simp [InQ1] at h1
  | nv => simp [InQ1] at h1

theorem Fd_disj {e e' : GV A → ℕ} (ht : Function.Injective t) {G F : AF A} (hG : G ∈ Fd A)
    (hF : F ∈ F1 A) : enc e t G ≠ enc e' t F := by
  intro h
  simp only [enc, Prod.mk.injEq] at h
  have hs := ht h.1
  obtain ⟨-, hd⟩ := mem_Fd.mp hG
  obtain ⟨-, hq⟩ := mem_F1.mp hF
  obtain ⟨k, a, b⟩ := G
  have hna := symOf_not_delta hq a
  cases k <;> simp only [IsDelta] at hd
  · exact hna.1 hs.symm
  · exact hna.2 hs.symm

/-- **No direction**: if the edit distance is at most `|Δ|`, the first formula is satisfiable
and the second is not. -/
theorem no_dir (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    (ht : Function.Injective t) {C₁ C₂ : DBInstance} {ρ : Equiv.Perm ℕ}
    (h1 : IsCoreOf C₁ ((F1 A).image (enc e₁ t)) []) (h2 : IsCoreOf C₂ ((F2 A).image (enc e₂ t)) [])
    (hc : (symmDiff C₁ (mapInst ρ C₂)).card ≤ (Fd A).card) :
    SatSide A true ∧ ¬SatSide A false := by
  classical
  -- `C₂` is all of `q₂`
  have hC2 : C₂ = (F2 A).image (enc e₂ t) := by
    obtain ⟨g2, hg2, -⟩ := h2.2.2.1
    have H2' := hom_sub h2.1 hg2
    refine subset_antisymm h2.1 fun f hf => ?_
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hf
    have := hg2 _ hf
    rwa [map_fixed (fixes_F2 he₂ ht H2' hF)] at this
  obtain ⟨g1, hg1, -⟩ := h1.2.2.1
  have H1 := hg1
  have H1' := hom_sub h1.1 H1
  -- the database atoms are in `C₁`
  have hD : ∀ σ, ∀ F ∈ FD A σ, enc e₁ t F ∈ C₁ := by
    intro σ F hF
    have := H1 _ (Finset.mem_image_of_mem _ (FD_sub_F1 σ hF))
    rwa [map_fixed fun w hw => fixes_DV he₁ ht H1' md_mem_F1
      (args_D (mem_FD.mp hF).2 hw)] at this
  set e₃ : GV A → ℕ := ⇑ρ ∘ e₂ with he₃def
  have he₃ : Function.Injective e₃ := ρ.injective.comp he₂
  rw [hC2, mapInst_image] at hc
  -- the symmetric difference is exactly `Δ`
  have hΔC : ∀ G ∈ Fd A, enc e₃ t G ∉ C₁ := by
    intro G hG hmem
    obtain ⟨F, hF, hFe⟩ := Finset.mem_image.mp (h1.1 hmem)
    exact Fd_disj ht hG hF hFe.symm
  have hsub : (Fd A).image (enc e₃ t) ⊆ symmDiff C₁ ((F2 A).image (enc e₃ t)) := by
    intro f hf
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hf
    rw [symmDiff_def, Finset.mem_union]
    exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Fd_sub_F2 hG), hΔC G hG⟩)
  have hcardΔ : ((Fd A).image (enc e₃ t)).card = (Fd A).card :=
    Finset.card_image_of_injOn (enc_injOn he₃ ht _ Fd_valid)
  have hsd : symmDiff C₁ ((F2 A).image (enc e₃ t)) = (Fd A).image (enc e₃ t) :=
    (Finset.eq_of_subset_of_card_le hsub (hc.trans hcardΔ.symm.le)).symm
  -- hence `C₁` is the rest of `q₂`, renamed
  have hC1 : C₁ = (Fm A).image (enc e₃ t) := by
    ext f
    constructor
    · intro hf
      have hnot : f ∉ symmDiff C₁ ((F2 A).image (enc e₃ t)) := by
        rw [hsd]
        intro hm
        obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hm
        exact hΔC G hG hf
      rw [symmDiff_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hnot
      push_neg at hnot
      have hfT := hnot.1 hf
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hfT
      by_cases hd : IsDelta G.1
      · exact absurd hf (hΔC G (mem_Fd.mpr ⟨(mem_F2.mp hG).1, hd⟩))
      · rw [Fm_eq]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hG, hd⟩)
    · intro hf
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hf
      by_contra hn
      have : enc e₃ t G ∈ symmDiff C₁ ((F2 A).image (enc e₃ t)) := by
        rw [symmDiff_def, Finset.mem_union]
        exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Fm_sub_F2 hG), hn⟩)
      rw [hsd] at this
      obtain ⟨G', hG', hGe⟩ := Finset.mem_image.mp this
      have := enc_inj he₃ ht (Fd_valid _ hG') (Fm_valid _ hG) hGe
      subst this
      rw [Fm_eq] at hG
      exact (Finset.mem_filter.mp hG).2 (mem_Fd.mp hG').2
  -- side counting for `ψ`
  have hψpart : ∀ F ∈ F1s A false, enc e₁ t F ∈ C₁ := by
    have hss : C₁.filter (fun f => ∃ g : GS A, sideS g.1 = some false ∧ t g = f.1) ⊆
        (F1s A false).image (enc e₁ t) := by
      intro f hf
      obtain ⟨hf1, hf2⟩ := Finset.mem_filter.mp hf
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp (h1.1 hf1)
      exact Finset.mem_image_of_mem _ (mem_F1s.mpr ⟨mem_F1.mp hF, (PS_enc ht false F).mp hf2⟩)
    have hcard : ((F1s A false).image (enc e₁ t)).card ≤
        (C₁.filter (fun f => ∃ g : GS A, sideS g.1 = some false ∧ t g = f.1)).card := by
      rw [Finset.card_image_of_injOn (enc_injOn he₁ ht _ fun F hF => F1_valid F (F1s_sub_F1 _ hF)),
        hC1, Finset.filter_image, Finset.card_image_of_injOn (enc_injOn he₃ ht _
          fun F hF => Fm_valid F (Finset.mem_filter.mp hF).1), F1s_false_eq]
      refine le_of_eq (congrArg Finset.card (Finset.filter_congr fun F _ => ?_))
      exact (PS_enc ht false F).symm
    have heq := Finset.eq_of_subset_of_card_le hss hcard
    intro F hF
    have : enc e₁ t F ∈ C₁.filter (fun f => ∃ g : GS A, sideS g.1 = some false ∧ t g = f.1) := by
      rw [heq]; exact Finset.mem_image_of_mem _ hF
    exact (Finset.mem_filter.mp this).1
  -- `C₁` is the rest of `q₁`
  have hC1' : C₁ = (Fm A).image (enc e₁ t) := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun f hf => ?_) ?_
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨σ, hσ⟩ := side_some_of_InQ1 (mem_Fm.mp hF).2.1
      cases σ
      · exact hψpart F (mem_F1s.mpr ⟨mem_F1.mp (Fm_sub_F1 hF), hσ⟩)
      · exact hD true F (mem_FD.mpr ⟨Fm_valid F hF, Fm_side_true hF hσ⟩)
    · rw [hC1, Finset.card_image_of_injOn (enc_injOn he₃ ht _ Fm_valid),
        Finset.card_image_of_injOn (enc_injOn he₁ ht _ Fm_valid)]
  obtain ⟨c₀⟩ := ‹Nonempty A›
  refine ⟨?_, fun hψ => ?_⟩
  · -- `φ` is satisfiable: the clause variables of `φ` cannot stay
    refine sat_of_not_fixed he₁ ht F1_valid H1' (selQ_mem_F1 true) (kQ_mem_F1 true)
      ⟨(.u true, c₀), Or.inl rfl, fun hfix => ?_⟩
    have := H1 _ (Finset.mem_image_of_mem _ (selQ_mem_F1 true c₀))
    rw [map_fixed (by simpa using hfix), hC1'] at this
    obtain ⟨G, hG, hGe⟩ := Finset.mem_image.mp this
    have := enc_inj he₁ ht (Fm_valid _ hG) (F1_valid _ (selQ_mem_F1 true c₀)) hGe
    subst this
    exact (mem_Fm.mp hG).2.2 rfl
  · -- `ψ` is not: its satisfying map would be a non-surjective endomorphism of `C₁`
    obtain ⟨g, hg1, hg2, hg3⟩ := exists_satMap hψ
    have hhom : IsHom (liftN e₁ g) C₁ [] C₁ [] := by
      rw [hC1']
      refine isHom_liftN he₁ fun F hF => ?_
      by_cases hq : IsQ false F.1
      · obtain ⟨G, hGv, hGd, hs, ha⟩ := hg3 F (Fm_valid F hF) hq
        exact ⟨G, FD_sub_Fm false (mem_FD.mpr ⟨hGv, hGd⟩), hs, ha⟩
      · refine ⟨F, hF, rfl, ?_⟩
        conv_lhs => rw [← List.map_id (argsOf F)]
        refine List.map_congr_left fun w hw => (hg1 w ?_).symm
        obtain ⟨σ, hσ⟩ := Fm_D hF hq
        exact not_QV_of_DV (args_D hσ hw) false
    have hw : e₁ (.u false, c₀) ∈ adom C₁ := by
      rw [hC1', mem_adom_image]
      exact ⟨_, selQ_mem_Fm c₀, (.u false, c₀), by simp, rfl⟩
    obtain ⟨n, hn, hnw⟩ := h1.2.1 _ hhom _ hw
    rw [hC1', mem_adom_image] at hn
    obtain ⟨F, -, w, -, rfl⟩ := hn
    rw [liftN_e he₁] at hnw
    have hgw := he₁ hnw
    by_cases hqw : IsQV false w
    · obtain ⟨σ, s, hk⟩ := hg2 w hqw
      rw [hgw] at hk
      simp at hk
    · rw [hg1 w hqw] at hgw
      exact hqw (hgw ▸ Or.inl rfl)

end Main

end EDHard
