import Proof.Mem.Abs

/-!
# Renamings as relations, and symmetric differences by counting
-/

namespace Mem

open Problem

variable {W σ α : Type}

/-! ### Renamings as relations -/

/-- A relation `R` from source slots to target positions, read as a partial renaming of
values: functional, injective and closed. -/
structure RenRel (src : σ → ℕ) (valid : σ → Prop) (val : W → ℕ) (tgt : W → Prop)
    (R : σ → W → Prop) : Prop where
  range : ∀ s w, R s w → valid s ∧ tgt w
  func : ∀ s s' w w', R s w → R s' w' → src s = src s' → val w = val w'
  inj : ∀ s s' w w', R s w → R s' w' → val w = val w' → src s = src s'
  sclosed : ∀ s s' w, R s w → valid s' → src s = src s' → R s' w
  tclosed : ∀ s w w', R s w → tgt w' → val w = val w' → R s w'

/-- A permutation compatible with a relation. -/
def Compat (src : σ → ℕ) (valid : σ → Prop) (val : W → ℕ) (tgt : W → Prop) (R : σ → W → Prop)
    (ρ : Equiv.Perm ℕ) : Prop :=
  ∀ s w, valid s → tgt w → (R s w ↔ ρ (src s) = val w)

theorem renRel_of_compat [Finite W] {src : σ → ℕ} {valid : σ → Prop} {val : W → ℕ} {tgt : W → Prop}
    (ρ : Equiv.Perm ℕ) :
    RenRel src valid val tgt (fun s w => valid s ∧ tgt w ∧ ρ (src s) = val w) := by
  refine ⟨fun s w h => ⟨h.1, h.2.1⟩, ?_, ?_, ?_, ?_⟩
  · rintro s s' w w' ⟨-, -, h1⟩ ⟨-, -, h2⟩ he; rw [← h1, ← h2, he]
  · rintro s s' w w' ⟨-, -, h1⟩ ⟨-, -, h2⟩ he; exact ρ.injective (by rw [h1, h2, he])
  · rintro s s' w ⟨-, h1, h2⟩ hs' he; exact ⟨hs', h1, he ▸ h2⟩
  · rintro s w w' ⟨h0, -, h2⟩ hw' he; exact ⟨h0, hw', h2.trans he⟩

theorem compat_of_def {src : σ → ℕ} {valid : σ → Prop} {val : W → ℕ} {tgt : W → Prop}
    (ρ : Equiv.Perm ℕ) :
    Compat src valid val tgt (fun s w => valid s ∧ tgt w ∧ ρ (src s) = val w) ρ := by
  intro s w hs hw
  exact ⟨fun h => h.2.2, fun h => ⟨hs, hw, h⟩⟩

/-- A functional injective closed relation is compatible with some permutation. -/
theorem exists_compat [Fintype W] {src : σ → ℕ} {valid : σ → Prop} {val : W → ℕ} {tgt : W → Prop}
    {R : σ → W → Prop} (hR : RenRel src valid val tgt R) (Vs : Finset ℕ)
    (hVs : ∀ s, valid s → src s ∈ Vs) :
    ∃ ρ : Equiv.Perm ℕ, Compat src valid val tgt R ρ := by
  classical
  -- the values of the source that are mapped
  let Dom : Finset ℕ := Vs.filter fun v => ∃ s w, R s w ∧ src s = v
  let f : ℕ → ℕ := fun v => if h : ∃ s w, R s w ∧ src s = v then val h.choose_spec.choose else 0
  have hf : ∀ s w, R s w → f (src s) = val w := by
    intro s w h
    have hex : ∃ s' w', R s' w' ∧ src s' = src s := ⟨s, w, h, rfl⟩
    simp only [f, dif_pos hex]
    exact hR.func _ _ _ _ hex.choose_spec.choose_spec.1 h hex.choose_spec.choose_spec.2
  -- a bound on all target values
  let M : ℕ := (Finset.univ.image val).sup id + 1
  have hM : ∀ w, val w < M := by
    intro w
    have : val w ≤ (Finset.univ.image val).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ w))
    omega
  let g : ℕ → ℕ := fun v => if ∃ s w, R s w ∧ src s = v then f v else M + v
  have hginj : Set.InjOn g Vs := by
    intro v hv v' hv' he
    simp only [g] at he
    by_cases h1 : ∃ s w, R s w ∧ src s = v <;> by_cases h2 : ∃ s w, R s w ∧ src s = v'
    · rw [if_pos h1, if_pos h2] at he
      obtain ⟨s, w, hsw, rfl⟩ := h1
      obtain ⟨s', w', hsw', rfl⟩ := h2
      rw [hf _ _ hsw, hf _ _ hsw'] at he
      exact hR.inj _ _ _ _ hsw hsw' he
    · rw [if_pos h1, if_neg h2] at he
      obtain ⟨s, w, hsw, rfl⟩ := h1
      rw [hf _ _ hsw] at he
      have := hM w; omega
    · rw [if_neg h1, if_pos h2] at he
      obtain ⟨s', w', hsw', rfl⟩ := h2
      rw [hf _ _ hsw'] at he
      have := hM w'; omega
    · rw [if_neg h1, if_neg h2] at he; omega
  obtain ⟨ρ, hρ⟩ := exists_perm_extend Vs g hginj
  refine ⟨ρ, fun s w hs hw => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hρ _ (hVs s hs)]
    have hex : ∃ s' w', R s' w' ∧ src s' = src s := ⟨s, w, h, rfl⟩
    simp only [g, if_pos hex]; exact hf _ _ h
  · rw [hρ _ (hVs s hs)] at h
    simp only [g] at h
    by_cases hex : ∃ s' w', R s' w' ∧ src s' = src s
    · rw [if_pos hex] at h
      obtain ⟨s', w', hsw', he⟩ := hex
      rw [← he, hf _ _ hsw'] at h
      have h1 := hR.sclosed _ _ _ hsw' hs he
      exact hR.tclosed _ _ _ h1 hw h
    · rw [if_neg hex] at h
      have := hM w; omega

/-! ### Symmetric differences by counting -/

/-- The atoms of `S` hit by the renaming `R` onto the atom `t` of block `h` of `P`. -/
def Hit (P : PD W) (S : Side α σ) (R : σ → W → Prop) (a : α) (t : W) : Prop :=
  S.symv a = P.val t ∧ (S.slots a).length = (P.args t).length ∧
    ∀ (j : ℕ) (hj : j < (S.slots a).length) (hj' : j < (P.args t).length),
      ∃ w, R ((S.slots a)[j]) w ∧ P.val w = P.val ((P.args t)[j])

theorem hit_iff (P : PD W) (S : Side α σ) {R : σ → W → Prop} {ρ : Equiv.Perm ℕ}
    {valid : σ → Prop} {tgt : W → Prop}
    (hc : Compat S.var valid P.val tgt R ρ) (hR : ∀ s w, R s w → valid s ∧ tgt w)
    {a : α} (hva : ∀ s ∈ S.slots a, valid s) {t : W} (ht : ∀ b ∈ P.args t, tgt b) :
    Hit P S R a t ↔ renameAtom ρ (S.atom a) = P.atm t := by
  simp only [Hit, renameAtom, Side.atom, PD.atm, Prod.mk.injEq, List.map_map]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, List.ext_getElem (by simp [h2]) fun j hj hj' => ?_⟩
    simp only [List.length_map] at hj hj'
    obtain ⟨w, hw, hwv⟩ := h3 j hj hj'
    simp only [List.getElem_map, Function.comp_apply]
    rw [(hc _ _ (hR _ _ hw).1 (hR _ _ hw).2).mp hw, hwv]
  · rintro ⟨h1, h2⟩
    have hl : (S.slots a).length = (P.args t).length := by
      have := congrArg List.length h2; simpa using this
    refine ⟨h1, hl, fun j hj hj' => ⟨(P.args t)[j], ?_, rfl⟩⟩
    have := congrArg (fun l => l[j]?) h2
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj',
      Option.map_some, Option.some.injEq, Function.comp_apply] at this
    exact (hc _ _ (hva _ (List.getElem_mem hj)) (ht _ (List.getElem_mem hj'))).mpr this

end Mem

namespace Mem

open Problem

variable {W σ α : Type}

theorem card_symmDiff_eq (A B : Finset Atom) :
    (symmDiff A B).card = (A \ B).card + (B \ A).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  exact disjoint_sdiff_sdiff

/-- The size of a symmetric difference, counted with a hit relation. -/
theorem card_symmDiff_hit [DecidableEq W] [DecidableEq α] (P : PD W) (C : Finset W)
    (hC : Set.InjOn P.atm C) (S : Side α σ) (hS : Set.InjOn S.atom S.ids) (ρ : Equiv.Perm ℕ)
    (hit : α → W → Prop) [∀ a t, Decidable (hit a t)]
    (hiff : ∀ a ∈ S.ids, ∀ t ∈ C, hit a t ↔ renameAtom ρ (S.atom a) = P.atm t) :
    (symmDiff (C.image P.atm) (S.facts.image (renameAtom ρ))).card =
      (C.filter fun t => ¬ ∃ a ∈ S.ids, hit a t).card +
        (S.ids.filter fun a => ¬ ∃ t ∈ C, hit a t).card := by
  classical
  rw [card_symmDiff_eq]
  congr 1
  · have : C.image P.atm \ S.facts.image (renameAtom ρ) =
        (C.filter fun t => ¬ ∃ a ∈ S.ids, hit a t).image P.atm := by
      ext β
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hn⟩
        refine ⟨t, ⟨ht, fun ⟨a, ha, hat⟩ => hn ?_⟩, rfl⟩
        refine ⟨S.atom a, (S.mem_facts).mpr ⟨a, ha, rfl⟩, ((hiff a ha t ht).mp hat)⟩
      · rintro ⟨t, ⟨ht, hn⟩, rfl⟩
        refine ⟨⟨t, ht, rfl⟩, fun ⟨β, hβ, he⟩ => hn ?_⟩
        obtain ⟨a, ha, rfl⟩ := (S.mem_facts).mp hβ
        exact ⟨a, ha, (hiff a ha t ht).mpr he⟩
    rw [this, Finset.card_image_of_injOn (hC.mono (by intro t ht; exact (Finset.mem_filter.mp ht).1))]
  · have : S.facts.image (renameAtom ρ) \ C.image P.atm =
        (S.ids.filter fun a => ¬ ∃ t ∈ C, hit a t).image (renameAtom ρ ∘ S.atom) := by
      ext β
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Function.comp_apply]
      constructor
      · rintro ⟨⟨γ, hγ, rfl⟩, hn⟩
        obtain ⟨a, ha, rfl⟩ := (S.mem_facts).mp hγ
        refine ⟨a, ⟨ha, fun ⟨t, ht, hat⟩ => hn ⟨t, ht, ((hiff a ha t ht).mp hat).symm⟩⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hn⟩, rfl⟩
        refine ⟨⟨S.atom a, (S.mem_facts).mpr ⟨a, ha, rfl⟩, rfl⟩, fun ⟨t, ht, he⟩ => hn ?_⟩
        exact ⟨t, ht, (hiff a ha t ht).mpr he.symm⟩
    rw [this, Finset.card_image_of_injOn]
    intro a ha a' ha' he
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha ha'
    exact hS ha.1 ha'.1 (renameAtom_injective ρ.injective he)

end Mem
