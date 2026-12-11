import Proof.UpDefs

/-!
# Renamings: invariance lemmas and normalization of fresh variables
-/

namespace Up

open Problem

/-- The variables of a finite set of atoms. -/
def fvars (I : Finset Atom) : Finset ℕ := I.biUnion (fun f => f.args.toFinset)

lemma mem_fvars {I : Finset Atom} {v : ℕ} : v ∈ fvars I ↔ ∃ f ∈ I, v ∈ f.args := by
  simp [fvars]

lemma image_map_eq_self {C : Finset Atom} {σ : ℕ → ℕ} (h : ∀ f ∈ C, ∀ v ∈ f.args, σ v = v) :
    C.image (Atom.map σ) = C := by
  ext f
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [Atom.map_congr (h g hg), Atom.map_id']; exact hg
  · intro hf
    exact ⟨f, hf, by rw [Atom.map_congr (h f hf), Atom.map_id']⟩

lemma symmDiffAtoms_image (σ : Equiv.Perm ℕ) (A B : Finset Atom) :
    symmDiffAtoms (A.image (Atom.map σ)) (B.image (Atom.map σ)) =
      (symmDiffAtoms A B).image (Atom.map σ) := by
  have hinj := Atom.map_injective σ.injective
  simp only [symmDiffAtoms, Finset.image_union, Finset.image_sdiff _ _ hinj]

lemma card_symmDiffAtoms_image (σ : Equiv.Perm ℕ) (A B : Finset Atom) :
    (symmDiffAtoms (A.image (Atom.map σ)) (B.image (Atom.map σ))).card =
      (symmDiffAtoms A B).card := by
  rw [symmDiffAtoms_image, card_image_map_perm]

lemma image_image_map (σ τ : ℕ → ℕ) (C : Finset Atom) :
    (C.image (Atom.map σ)).image (Atom.map τ) = C.image (Atom.map (τ ∘ σ)) := by
  rw [Finset.image_image]
  congr 1
  funext f
  simp [Atom.map_map]

lemma map_symm_map (σ : Equiv.Perm ℕ) (f : Atom) : (f.map σ).map σ.symm = f := by
  rw [Atom.map_map]
  have : (⇑σ.symm ∘ ⇑σ) = id := by funext x; simp
  rw [this, Atom.map_id]

lemma map_map_symm (σ : Equiv.Perm ℕ) (f : Atom) : (f.map σ.symm).map σ = f := by
  rw [Atom.map_map]
  have : (⇑σ ∘ ⇑σ.symm) = id := by funext x; simp
  rw [this, Atom.map_id]

lemma adom_image_perm (σ : Equiv.Perm ℕ) (C : Finset Atom) :
    adom (C.image (Atom.map σ)) = σ '' adom C := adom_image σ C

lemma isCore_image (σ : Equiv.Perm ℕ) {C : Finset Atom} {a : List ℕ} (hC : IsCore C a) :
    IsCore (C.image (Atom.map σ)) (a.map σ) := by
  intro h hh v hv
  let h' : ℕ → ℕ := σ.symm ∘ h ∘ σ
  have hh' : IsHom h' C a C a := by
    refine ⟨fun f hf => ?_, ?_⟩
    · have h1 : (f.map σ).map h ∈ C.image (Atom.map σ) := hh.1 _ (Finset.mem_image_of_mem _ hf)
      obtain ⟨g, hg, hgf⟩ := Finset.mem_image.1 h1
      have : f.map h' = g := by
        simp only [h']
        rw [← Atom.map_map, ← Atom.map_map, ← hgf, map_symm_map]
      rw [this]; exact hg
    · have := hh.2
      simp only [h', ← List.map_map]
      rw [this]
      simp [List.map_map]
  rw [adom_image_perm] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  obtain ⟨u, hu, hu'⟩ := hC h' hh' w hw
  refine ⟨σ u, by rw [adom_image_perm]; exact ⟨u, hu, rfl⟩, ?_⟩
  simp only [h', Function.comp_apply] at hu'
  rw [← hu']; simp

/-- **Normalization.** A permutation fixing `F` can send any finite set of points into
`F ∪ (M, M + |S|]`, where `M` bounds `F`. -/
theorem normalize (F S : Finset ℕ) :
    ∃ τ : Equiv.Perm ℕ, (∀ v ∈ F, τ v = v) ∧
      ∀ s ∈ S, τ s ∈ F ∨ (F.sup id < τ s ∧ τ s ≤ F.sup id + S.card) := by
  classical
  let M := F.sup id
  let T := S.filter (· ∉ F)
  let l := T.toList
  let f : ℕ → ℕ := fun v => if v ∈ F then v else M + 1 + l.idxOf v
  have hF : ∀ v ∈ F, v ≤ M := fun v hv => Finset.le_sup (f := id) hv
  have hT : ∀ v ∈ T, M < f v ∧ f v ≤ M + S.card := by
    intro v hv
    have hvF : v ∉ F := (Finset.mem_filter.1 hv).2
    have hidx : l.idxOf v < l.length := List.idxOf_lt_length_of_mem (by simpa [l] using hv)
    have hl : l.length ≤ S.card := by
      simp only [l, Finset.length_toList]; exact Finset.card_filter_le _ _
    simp only [f, hvF, ite_false]
    omega
  have hinj : Set.InjOn f ((F ∪ T : Finset ℕ) : Set ℕ) := by
    intro u hu w hw e
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu hw
    rcases hu with hu | hu <;> rcases hw with hw | hw
    · simpa [f, hu, hw] using e
    · have hwF : w ∉ F := (Finset.mem_filter.1 hw).2
      have := hF u hu; simp only [f, hu, hwF, ite_true, ite_false] at e; omega
    · have huF : u ∉ F := (Finset.mem_filter.1 hu).2
      have := hF w hw; simp only [f, hw, huF, ite_true, ite_false] at e; omega
    · have huF : u ∉ F := (Finset.mem_filter.1 hu).2
      have hwF : w ∉ F := (Finset.mem_filter.1 hw).2
      simp only [f, huF, hwF, ite_false] at e
      have e' : l.idxOf u = l.idxOf w := by omega
      exact (List.idxOf_inj (by simpa [l] using hu)).1 e'
  obtain ⟨τ, hτ⟩ := exists_perm_extending (F ∪ T) f hinj
  refine ⟨τ, fun v hv => ?_, fun s hs => ?_⟩
  · rw [hτ v (Finset.mem_union_left _ hv)]; simp [f, hv]
  · by_cases hsF : s ∈ F
    · left; rw [hτ s (Finset.mem_union_left _ hsF)]; simp [f, hsF]
    · right
      have hsT : s ∈ T := Finset.mem_filter.2 ⟨hs, hsF⟩
      rw [hτ s (Finset.mem_union_right _ hsT)]
      exact hT s hsT

end Up
