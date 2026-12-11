import Proof.UpSem

/-!
# Upper bound, part 2: invariance under renaming and counting
-/

namespace Problem

open Finset

lemma rename_symm_rename (σ : Equiv.Perm ℕ) (α : Atom) :
    (α.rename σ).rename σ.symm = α := by
  rw [Atom.rename_rename]; simp

lemma rename_rename_symm (σ : Equiv.Perm ℕ) (α : Atom) :
    (α.rename σ.symm).rename σ = α := by
  rw [Atom.rename_rename]; simp

/-- Cores are preserved by permutations of the variables. -/
lemma IsCoreEx.perm {C : Finset Atom} {t : List ℕ} (h : IsCoreEx (C, t)) (σ : Equiv.Perm ℕ) :
    IsCoreEx (C.image (Atom.rename σ), t.map σ) := by
  intro f hf v hv
  -- conjugate `f` back to `C`
  have hg : IsHom (C, t) (C, t) (fun x => σ.symm (f (σ x))) := by
    refine ⟨?_, fun α hα => ?_⟩
    · have h1 : (t.map σ).map f = t.map σ := hf.1
      have : t.map (fun x => σ.symm (f (σ x))) = ((t.map σ).map f).map σ.symm := by
        simp [List.map_map, Function.comp_def]
      rw [this, h1]; simp [List.map_map, Function.comp_def]
    · have h2 := hf.2 _ (mem_image_of_mem _ hα)
      obtain ⟨β, hβ, e⟩ := mem_image.1 h2
      have : α.rename (fun x => σ.symm (f (σ x))) = β := by
        have e' := congrArg (Atom.rename σ.symm) e
        rw [rename_symm_rename, Atom.rename_rename, Atom.rename_rename] at e'
        rw [← e']
      rw [this]; exact hβ
  rw [adom_image_rename] at hv ⊢
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
  obtain ⟨u, hu, e⟩ := h _ hg w hw
  refine ⟨σ u, mem_image_of_mem _ hu, ?_⟩
  rw [← e]; simp

/-- A permutation is an isomorphism of an example onto its image. -/
lemma isHom_perm (C : Finset Atom) (t : List ℕ) (σ : Equiv.Perm ℕ) :
    IsHom (C, t) (C.image (Atom.rename σ), t.map σ) σ :=
  ⟨rfl, fun α hα => mem_image_of_mem _ hα⟩

lemma isHom_perm_symm (C : Finset Atom) (t : List ℕ) (σ : Equiv.Perm ℕ) :
    IsHom (C.image (Atom.rename σ), t.map σ) (C, t) σ.symm := by
  refine ⟨by simp [List.map_map, Function.comp_def], fun α hα => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := mem_image.1 hα
  rw [rename_symm_rename]; exact hβ

/-- The existence of an admissible renaming between two lists of answer variables. -/
lemma lk_zip_getElem {l₁ l₂ : List ℕ} (h₂ : l₂.Nodup) (hlen : l₂.length = l₁.length) (i : ℕ)
    (hi : i < l₂.length) : Up.lk (l₂.zip l₁) l₂[i] = l₁[i] := by
  apply Up.lk_of_mem
  · rw [List.map_fst_zip (by omega)]; exact h₂
  · have : (l₂.zip l₁)[i]'(by simp; omega) = (l₂[i], l₁[i]) := by simp
    rw [← this]; exact List.getElem_mem _

lemma exists_perm_map_eq {l₁ l₂ : List ℕ} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hlen : l₂.length = l₁.length) : ∃ ρ : Equiv.Perm ℕ, l₂.map ρ = l₁ := by
  have hinj : Set.InjOn (Up.lk (l₂.zip l₁)) (l₂.toFinset : Set ℕ) := by
    intro u hu u' hu' e
    simp only [List.coe_toFinset, Set.mem_ofPred_eq] at hu hu'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu'
    rw [lk_zip_getElem h₂ hlen i hi, lk_zip_getElem h₂ hlen j hj] at e
    have := (List.Nodup.getElem_inj_iff h₁).1 e
    simp [this]
  obtain ⟨ρ, hρ⟩ := exists_perm_extend _ _ hinj
  refine ⟨ρ, List.ext_getElem (by simp [hlen]) fun i hi hi' => ?_⟩
  simp only [List.getElem_map]
  rw [hρ _ (by simp), lk_zip_getElem h₂ hlen i (by simpa using hi)]

/-! ### Counting -/

lemma card_symmDiff_eq (A B : Finset Atom) :
    ((A \ B) ∪ (B \ A)).card + 2 * (A ∩ B).card = A.card + B.card := by
  rw [card_union_of_disjoint (disjoint_sdiff_sdiff)]
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_sdiff_add_card_inter B A
  rw [inter_comm] at h2
  omega

lemma val_add_inter (C₁ C₂ : Finset Atom) (ρ : Equiv.Perm ℕ) :
    val C₁ C₂ ρ + 2 * (C₁ ∩ C₂.image (Atom.rename ρ)).card = C₁.card + C₂.card := by
  unfold val
  rw [card_symmDiff_eq, card_image_of_injective _ (Atom.rename_injective_of_injective ρ.injective)]

end Problem
