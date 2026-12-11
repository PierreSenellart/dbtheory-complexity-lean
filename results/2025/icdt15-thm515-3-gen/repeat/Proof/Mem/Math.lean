import Proof.Basic
import Mathlib.Data.Finset.SymmDiff

/-!
# Mathematical lemmas for the membership proof

Permutation extension, renaming invariance, uniqueness of cores, the core query.
-/

namespace Problem

open Finset

/-! ### Extending a finite injection to a permutation -/

theorem exists_perm_extend (s : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f s) :
    ∃ σ : Equiv.Perm ℕ, ∀ v ∈ s, σ v = f v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s ha ih =>
    obtain ⟨σ', hσ'⟩ := ih (hf.mono (by simp))
    refine ⟨σ'.trans (Equiv.swap (σ' a) (f a)), ?_⟩
    intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · simp
    · simp only [Equiv.trans_apply]
      rw [hσ' v hv]
      have hva : v ≠ a := fun h => ha (h ▸ hv)
      apply Equiv.swap_apply_of_ne_of_ne
      · rw [← hσ' v hv]; exact fun h => hva (σ'.injective h)
      · intro h
        exact hva (hf (by simp [hv]) (by simp) h)

theorem exists_perm_extend_set {s : Set ℕ} (hs : s.Finite) (f : ℕ → ℕ) (hf : Set.InjOn f s) :
    ∃ σ : Equiv.Perm ℕ, ∀ v ∈ s, σ v = f v := by
  obtain ⟨σ, h⟩ := exists_perm_extend hs.toFinset f (by simpa using hf)
  exact ⟨σ, fun v hv => h v (by simpa using hv)⟩

/-! ### Renaming -/

theorem renameAtom_injective {ρ : ℕ → ℕ} (hρ : Function.Injective ρ) :
    Function.Injective (renameAtom ρ) := by
  intro α β h
  simp only [renameAtom, Prod.mk.injEq] at h
  exact Prod.ext h.1 (List.map_injective_iff.mpr hρ h.2)

theorem renameAtom_perm_symm (σ : Equiv.Perm ℕ) (α : Atom) :
    renameAtom σ.symm (renameAtom σ α) = α := by
  rw [← renameAtom_comp]
  have : (⇑σ.symm ∘ ⇑σ) = id := by funext v; simp
  rw [this, renameAtom_id]

theorem renameAtom_perm_symm' (σ : Equiv.Perm ℕ) (α : Atom) :
    renameAtom σ (renameAtom σ.symm α) = α := by
  have := renameAtom_perm_symm σ.symm α
  simpa using this

/-- Two queries are equivalent when they have the same answer tuple and canonical facts. -/
def Equi (p p' : CQ) : Prop := p.answer = p'.answer ∧ canonicalFacts p = canonicalFacts p'

theorem answers_equi {p p' : CQ} (h : Equi p p') (I : Finset Atom) (a : List ℕ) :
    Answers p I a ↔ Answers p' I a := by
  simp only [answers_iff_hom, h.1, h.2]

theorem isCoreOf_equi {p p' : CQ} (h : Equi p p') (C : Finset Atom) :
    IsCoreOf p C ↔ IsCoreOf p' C := by
  simp only [IsCoreOf, h.1, h.2]

theorem editDistValues_equi {q p p' : CQ} (h : Equi p p') :
    editDistValues q p = editDistValues q p' := by
  simp only [editDistValues, isCoreOf_equi h, h.1]

/-- The renaming of a query. -/
def renameCQ (σ : ℕ → ℕ) (p : CQ) : CQ := ⟨p.answer.map σ, p.body.map (renameAtom σ)⟩

theorem cf_renameCQ (σ : ℕ → ℕ) (p : CQ) :
    canonicalFacts (renameCQ σ p) = (canonicalFacts p).image (renameAtom σ) := by
  classical
  ext α; simp [canonicalFacts, renameCQ]

theorem answers_renameCQ (σ : Equiv.Perm ℕ) (p : CQ) (I : Finset Atom) (a : List ℕ) :
    Answers (renameCQ σ p) I a ↔ Answers p I a := by
  constructor
  · rintro ⟨h, hh, ha⟩
    refine ⟨h ∘ σ, fun α hα => ?_, ?_⟩
    · rw [renameAtom_comp]
      exact hh _ (List.mem_map.mpr ⟨α, hα, rfl⟩)
    · rw [← List.map_map]; exact ha
  · rintro ⟨h, hh, ha⟩
    refine ⟨h ∘ σ.symm, fun α hα => ?_, ?_⟩
    · simp only [renameCQ, List.mem_map] at hα
      obtain ⟨β, hβ, rfl⟩ := hα
      rw [renameAtom_comp, renameAtom_perm_symm]
      exact hh β hβ
    · simp only [renameCQ, List.map_map]
      have : (h ∘ ⇑σ.symm) ∘ ⇑σ = h := by funext v; simp
      rw [this]; exact ha

theorem isHom_perm {σ : Equiv.Perm ℕ} {h : ℕ → ℕ} {I J : Finset Atom} {a b : List ℕ}
    (hh : IsHom h I a J b) :
    IsHom (σ ∘ h ∘ σ.symm) (I.image (renameAtom σ)) (a.map σ) (J.image (renameAtom σ)) (b.map σ) := by
  classical
  refine ⟨fun α hα => ?_, ?_⟩
  · rw [Finset.mem_image] at hα
    obtain ⟨β, hβ, rfl⟩ := hα
    rw [renameAtom_comp, renameAtom_comp, renameAtom_perm_symm]
    exact Finset.mem_image_of_mem _ (hh.1 β hβ)
  · rw [List.map_map]
    have : (⇑σ ∘ h ∘ ⇑σ.symm) ∘ ⇑σ = ⇑σ ∘ h := by funext v; simp
    rw [this, ← List.map_map, hh.2]

theorem adom_image_perm (σ : Equiv.Perm ℕ) (I : Finset Atom) (v : ℕ) :
    v ∈ adom (I.image (renameAtom σ)) ↔ σ.symm v ∈ adom I := by
  classical
  constructor
  · rintro ⟨α, hα, hv⟩
    rw [Finset.mem_image] at hα
    obtain ⟨β, hβ, rfl⟩ := hα
    simp only [renameAtom, List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨β, hβ, by simpa using hu⟩
  · rintro ⟨α, hα, hv⟩
    exact ⟨renameAtom σ α, Finset.mem_image_of_mem _ hα, by
      simp only [renameAtom, List.mem_map]; exact ⟨_, hv, by simp⟩⟩

theorem isCoreExample_perm (σ : Equiv.Perm ℕ) {C : Finset Atom} {a : List ℕ}
    (hC : IsCoreExample C a) : IsCoreExample (C.image (renameAtom σ)) (a.map σ) := by
  classical
  intro h hh v hv
  have hh' : IsHom (σ.symm ∘ h ∘ σ) C a C a := by
    have := isHom_perm (σ := σ.symm) hh
    rw [Finset.image_image, List.map_map] at this
    have e1 : (renameAtom σ.symm ∘ renameAtom σ) = id := by
      funext α; exact renameAtom_perm_symm σ α
    have e2 : (⇑σ.symm ∘ ⇑σ) = id := by funext v; simp
    rw [e1, e2, Finset.image_id, List.map_id] at this
    simpa using this
  obtain ⟨u, hu, huv⟩ := hC _ hh' (σ.symm v) ((adom_image_perm σ C v).mp hv)
  refine ⟨σ u, (adom_image_perm σ C (σ u)).mpr (by simpa using hu), ?_⟩
  have := congrArg σ huv
  simpa using this

theorem isCoreOf_renameCQ (σ : Equiv.Perm ℕ) (p : CQ) (C : Finset Atom) :
    IsCoreOf p C ↔ IsCoreOf (renameCQ σ p) (C.image (renameAtom σ)) := by
  classical
  have key : ∀ (τ : Equiv.Perm ℕ) (p : CQ) (C : Finset Atom), IsCoreOf p C →
      IsCoreOf (renameCQ τ p) (C.image (renameAtom τ)) := by
    intro τ p C ⟨h1, h2, ⟨f, hf⟩, ⟨g, hg⟩⟩
    refine ⟨?_, ?_, ⟨τ ∘ f ∘ τ.symm, ?_⟩, ⟨τ ∘ g ∘ τ.symm, ?_⟩⟩
    · rw [cf_renameCQ]; exact Finset.image_subset_image h1
    · exact isCoreExample_perm τ h2
    · have := isHom_perm (σ := τ) hf
      rw [cf_renameCQ]; exact this
    · have := isHom_perm (σ := τ) hg
      rw [cf_renameCQ]; exact this
  constructor
  · exact key σ p C
  · intro h
    have := key σ.symm _ _ h
    have e1 : renameCQ σ.symm (renameCQ σ p) = p := by
      simp only [renameCQ, List.map_map]
      have a1 : (⇑σ.symm ∘ ⇑σ) = id := by funext v; simp
      have a2 : (renameAtom σ.symm ∘ renameAtom σ) = id := by
        funext α; exact renameAtom_perm_symm σ α
      rw [a1, a2, List.map_id, List.map_id]
    have e2 : (C.image (renameAtom σ)).image (renameAtom σ.symm) = C := by
      rw [Finset.image_image]
      have a2 : (renameAtom σ.symm ∘ renameAtom σ) = id := by
        funext α; exact renameAtom_perm_symm σ α
      rw [a2, Finset.image_id]
    rwa [e1, e2] at this

theorem card_symmDiff_image_perm (σ : Equiv.Perm ℕ) (C D : Finset Atom) :
    (symmDiff (C.image (renameAtom σ)) (D.image (renameAtom σ))).card = (symmDiff C D).card := by
  classical
  rw [← Finset.image_symmDiff _ _ (renameAtom_injective σ.injective),
    Finset.card_image_of_injective _ (renameAtom_injective σ.injective)]

theorem editDistValues_renameCQ (σ : Equiv.Perm ℕ) (q p : CQ) :
    editDistValues q (renameCQ σ p) = editDistValues q p := by
  classical
  ext n
  constructor
  · rintro ⟨C1, C2', ρ, h1, h2, hans, rfl⟩
    have h2' : IsCoreOf p (C2'.image (renameAtom σ.symm)) := by
      rw [isCoreOf_renameCQ σ, Finset.image_image]
      have a2 : (renameAtom σ ∘ renameAtom σ.symm) = id := by
        funext α; exact renameAtom_perm_symm' σ α
      rwa [a2, Finset.image_id]
    refine ⟨C1, _, σ.trans ρ, h1, h2', ?_, ?_⟩
    · simp only [renameCQ, List.map_map] at hans
      rw [← hans]; rfl
    · rw [Finset.image_image]
      congr 2
      congr 1
      funext α
      simp only [Function.comp_apply, Equiv.coe_trans]
      rw [renameAtom_comp, renameAtom_perm_symm']
  · rintro ⟨C1, C2, ρ, h1, h2, hans, rfl⟩
    refine ⟨C1, C2.image (renameAtom σ), σ.symm.trans ρ, h1, (isCoreOf_renameCQ σ p C2).mp h2,
      ?_, ?_⟩
    · simp only [renameCQ, List.map_map, Equiv.coe_trans]
      rw [← hans]; congr 1; funext v; simp
    · rw [Finset.image_image]
      congr 2
      congr 1
      funext α
      simp only [Function.comp_apply, Equiv.coe_trans]
      rw [renameAtom_comp, renameAtom_perm_symm]

/-! ### Uniqueness of cores -/

theorem answer_mem_adom_core {p : CQ} (hsafe : ∀ v ∈ p.answer, ∃ α ∈ p.body, v ∈ α.2)
    {C : Finset Atom} (hC : IsCoreOf p C) : ∀ v ∈ p.answer, v ∈ adom C := by
  obtain ⟨-, -, ⟨f, hf⟩, -⟩ := hC
  intro v hv
  obtain ⟨α, hα, hvα⟩ := hsafe v hv
  have hfv : f v = v := by
    have := hf.2
    have hmem : v ∈ p.answer := hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have := congrArg (fun l => l[i]?) this
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.some.injEq] at this
    exact this
  refine ⟨renameAtom f α, hf.1 α (mem_canonicalFacts.mpr hα), ?_⟩
  simp only [renameAtom, List.mem_map]
  exact ⟨v, hvα, hfv⟩

/-- Two cores of a canonical example are isomorphic, by a renaming fixing the answer
variables. -/
theorem core_unique {p : CQ} (hsafe : ∀ v ∈ p.answer, ∃ α ∈ p.body, v ∈ α.2)
    {C C' : Finset Atom} (hC : IsCoreOf p C) (hC' : IsCoreOf p C') :
    ∃ σ : Equiv.Perm ℕ, p.answer.map σ = p.answer ∧ C' = C.image (renameAtom σ) := by
  classical
  obtain ⟨hs, hcore, ⟨g, hg⟩, -⟩ := hC
  obtain ⟨hs', hcore', ⟨h, hh⟩, -⟩ := hC'
  -- `h` maps `C` into `C'`, `g` maps `C'` into `C`
  have hhC : IsHom h C p.answer C' p.answer := ⟨fun α hα => hh.1 α (hs hα), hh.2⟩
  have hgC' : IsHom g C' p.answer C p.answer := ⟨fun α hα => hg.1 α (hs' hα), hg.2⟩
  have hinj : Set.InjOn h (adom C) := by
    have := core_endo_injOn hcore (hhC.comp hgC')
    intro u hu v hv huv
    exact this hu hv (by simp [huv])
  have hinj' : Set.InjOn g (adom C') := by
    have := core_endo_injOn hcore' (hgC'.comp hhC)
    intro u hu v hv huv
    exact this hu hv (by simp [huv])
  have hcard1 : C.card ≤ C'.card := by
    rw [← Finset.card_image_of_injOn (renameAtom_injOn hinj)]
    apply Finset.card_le_card
    intro β hβ; rw [Finset.mem_image] at hβ; obtain ⟨α, hα, rfl⟩ := hβ; exact hhC.1 α hα
  have hcard2 : C'.card ≤ C.card := by
    rw [← Finset.card_image_of_injOn (renameAtom_injOn hinj')]
    apply Finset.card_le_card
    intro β hβ; rw [Finset.mem_image] at hβ; obtain ⟨α, hα, rfl⟩ := hβ; exact hgC'.1 α hα
  have himg : C.image (renameAtom h) = C' := by
    apply Finset.eq_of_subset_of_card_le
    · intro β hβ; rw [Finset.mem_image] at hβ; obtain ⟨α, hα, rfl⟩ := hβ; exact hhC.1 α hα
    · rw [Finset.card_image_of_injOn (renameAtom_injOn hinj)]; exact hcard2
  obtain ⟨σ, hσ⟩ := exists_perm_extend_set (adom_finite C) h hinj
  refine ⟨σ, ?_, ?_⟩
  · have hans := answer_mem_adom_core hsafe ⟨hs, hcore, ⟨g, hg⟩, ⟨id, isHom_id_of_subset hs _⟩⟩
    calc p.answer.map σ = p.answer.map h := by
          apply List.map_congr_left; intro v hv; exact hσ v (hans v hv)
      _ = p.answer := hh.2
  · rw [← himg]
    apply Finset.image_congr
    intro α hα
    simp only [renameAtom, Prod.mk.injEq, true_and]
    apply List.map_congr_left
    intro v hv
    exact (hσ v ⟨α, hα, hv⟩).symm

end Problem
