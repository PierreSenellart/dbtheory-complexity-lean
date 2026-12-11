import Proof.MemHom

/-!
# The edit-distance bound, read off the structure

On a well-formed finite structure, `EditDistLe` of an instance read off it is the existence
of a certificate of relations on the structure, all of whose candidate core endomorphisms
are surjective.
-/

open Problem FirstOrder Language Structure DescriptiveComplexity Spec

set_option linter.unusedSectionVars false

namespace EDMem

variable {A : Type} [Language.editDist.Structure A]

/-- A partial injection between two named sets extends to a permutation of the names, sending
the unmatched names outside the range of the second naming. -/
theorem exists_perm_of_rel [Fintype A] {ν₁ ν₂ : A → ℕ} (h1 : Function.Injective ν₁)
    (h2 : Function.Injective ν₂) {R : A → A → Prop} (hF : Func R) (hI : InjR R) :
    ∃ ρ : Equiv.Perm ℕ, ∀ z y, R z y ↔ ρ (ν₂ z) = ν₁ y := by
  classical
  let K : ℕ := (Finset.univ.image ν₁).sup id + 1
  have hK : ∀ y, ν₁ y < K := fun y => by
    have := Finset.le_sup (f := id) (Finset.mem_image_of_mem ν₁ (Finset.mem_univ y))
    simp only [id] at this
    omega
  let f₀ : A → ℕ := fun z => if h : ∃ y, R z y then ν₁ h.choose else K + ν₂ z
  have hf₀ : ∀ z y, R z y → f₀ z = ν₁ y := by
    intro z y hzy
    have h : ∃ y, R z y := ⟨y, hzy⟩
    simp only [f₀, dite_eq_left h]
    rw [hF z _ _ h.choose_spec hzy]
  have hf₀' : ∀ z, (¬∃ y, R z y) → f₀ z = K + ν₂ z := fun z h => by
    simp only [f₀, dite_eq_right h]
  have hinj : Function.Injective f₀ := by
    intro z z' hzz
    by_cases hz : ∃ y, R z y <;> by_cases hz' : ∃ y, R z' y
    · obtain ⟨y, hy⟩ := hz
      obtain ⟨y', hy'⟩ := hz'
      rw [hf₀ z y hy, hf₀ z' y' hy'] at hzz
      rw [h1 hzz] at hy
      exact hI z z' y' hy hy'
    · obtain ⟨y, hy⟩ := hz
      rw [hf₀ z y hy, hf₀' z' hz'] at hzz
      have := hK y
      omega
    · obtain ⟨y', hy'⟩ := hz'
      rw [hf₀' z hz, hf₀ z' y' hy'] at hzz
      have := hK y'
      omega
    · rw [hf₀' z hz, hf₀' z' hz'] at hzz
      exact h2 (by omega)
  obtain ⟨ρ, hρ⟩ := exists_perm_comp h2 hinj
  refine ⟨ρ, fun z y => ⟨fun h => (hρ z).trans (hf₀ z y h), fun h => ?_⟩⟩
  rw [hρ z] at h
  by_cases hz : ∃ y, R z y
  · obtain ⟨y', hy'⟩ := hz
    rw [hf₀ z y' hy'] at h
    rwa [← h1 h]
  · rw [hf₀' z hz] at h
    have := hK y
    omega

section Main

variable [Fintype A] (hW : WFProp A)
include hW

theorem atom1_sym {a : A} (ha : EDAtom1 a) : ∃ s, EDSym a s := hW.2.2.2.2.2.2.2.2.2.1 a (Or.inl ha)
theorem atom2_sym {a : A} (ha : EDAtom2 a) : ∃ s, EDSym a s := hW.2.2.2.2.2.2.2.2.2.1 a (Or.inr ha)

/-- The facts of a subset `C` of the facts read off the atoms `Atom` are those of the atoms
whose fact is in `C`. -/
theorem sub_char {ν τ : A → ℕ} (hτ : Function.Injective τ) {Atom : A → Prop}
    {I C : DBInstance} (hI : ∀ f, f ∈ I ↔ ∃ a, Atom a ∧ FactRead ν τ a f) (hsub : C ⊆ I) :
    ∀ f, f ∈ C ↔ ∃ a, (Atom a ∧ ∃ g ∈ C, FactRead ν τ a g) ∧ FactRead ν τ a f := by
  intro f
  constructor
  · intro hf
    obtain ⟨a, ha, hfa⟩ := (hI f).mp (hsub hf)
    exact ⟨a, ⟨ha, f, hf, hfa⟩, hfa⟩
  · rintro ⟨a, ⟨-, g, hg, hga⟩, hfa⟩
    rwa [factRead_unique hW hτ hfa hga]

theorem image_char {ν τ : A → ℕ} {S : A → Prop} (hS : ∀ a, S a → ∃ s, EDSym a s)
    (hτ : Function.Injective τ) :
    ∀ f, f ∈ (open Classical in (Finset.univ.filter S).image (rfact ν τ)) ↔
      ∃ a, S a ∧ FactRead ν τ a f := by
  classical
  intro f
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfact_spec (exists_factRead hW ν τ (hS a ha))⟩
  · rintro ⟨a, ha, hfa⟩
    exact ⟨a, ha, (factRead_unique hW hτ (rfact_spec ⟨f, hfa⟩) hfa)⟩

theorem editDist_iff (hWc : WFc A) {x : Instance} (hx : Reads A x) :
    EditDistLe x.q1 x.q2 x.bound ↔
      ∃ (S1 S2 : A → Prop) (R G1 G2 W1 W2 : A → A → Prop), Cert S1 S2 R G1 G2 W1 W2 ∧
        ∀ H1 H2 : A → A → Prop, CoreC EDAns1 S1 H1 ∧ CoreC EDAns2 S2 H2 := by
  classical
  obtain ⟨ν₁, ν₂, τ, h1, h2, h3, hq1, hq2, hn⟩ := hx
  have hI1 := mem_canonInst hq1
  have hI2 := mem_canonInst hq2
  have hbnd : x.bound = (Finset.univ.filter fun b : A => EDBnd b).card := by
    rw [hn, Nat.card_eq_fintype_card, Fintype.card_subtype]
  constructor
  · rintro ⟨C₁, C₂, ρ, ⟨hsub1, hcore1, ⟨g1, hg1⟩, -⟩, ⟨hsub2, hcore2, ⟨g2, hg2⟩, -⟩, hans, hcard⟩
    have hC1 := sub_char hW h3 hI1 hsub1
    have hC2 := sub_char hW h3 hI2 hsub2
    set S1 : A → Prop := fun a => EDAtom1 a ∧ ∃ g ∈ C₁, FactRead ν₁ τ a g
    set S2 : A → Prop := fun a => EDAtom2 a ∧ ∃ g ∈ C₂, FactRead ν₂ τ a g
    have hS1 : ∀ a, S1 a → ∃ s, EDSym a s := fun a ha => atom1_sym hW ha.1
    have hS2 : ∀ a, S2 a → ∃ s, EDSym a s := fun a ha => atom2_sym hW ha.1
    set R : A → A → Prop := fun z y => ρ (ν₂ z) = ν₁ y
    -- matching through `ρ`
    have hRm : ∀ a b f g, FactRead ν₁ τ a f → FactRead ν₂ τ b g →
        ((g.1, g.2.map ρ) = f ↔ Match R b a) := fun a b f g hf hg =>
      map_eq_iff hW h3 hg hf ρ
    have hEq1 : ∀ a a' f f', FactRead ν₁ τ a f → FactRead ν₁ τ a' f' → f = f' →
        Match Eq a a' := by
      intro a a' f f' hf hf' he
      have := (map_eq_iff hW h3 hf hf' id).mp (by simpa using he)
      exact match_mono (fun y z hyz => h1 hyz) this
    have hEq2 : ∀ b b' g g', FactRead ν₂ τ b g → FactRead ν₂ τ b' g' → g = g' →
        Match Eq b b' := by
      intro b b' g g' hg hg' he
      have := (map_eq_iff hW h3 hg hg' id).mp (by simpa using he)
      exact match_mono (fun y z hyz => h2 hyz) this
    -- the symmetric difference injects into the bound
    set D := symmDiff C₁ (mapInst ρ C₂)
    have hmapI : ∀ f, f ∈ mapInst ρ C₂ ↔ ∃ g ∈ C₂, (g.1, g.2.map ρ) = f := fun f => by
      simp [mapInst]
    have hDcard : Fintype.card D ≤ Fintype.card {b : A // EDBnd b} := by
      rw [Fintype.card_coe, Fintype.card_subtype, ← hbnd]
      exact hcard
    obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hDcard
    set W1 : A → A → Prop := fun a e => ∃ f, ∃ hf : f ∈ D, FactRead ν₁ τ a f ∧ (ι ⟨f, hf⟩).1 = e
    set W2 : A → A → Prop := fun b e =>
      ∃ g, ∃ hg : (g.1, g.2.map ρ) ∈ D, FactRead ν₂ τ b g ∧ (ι ⟨_, hg⟩).1 = e
    refine ⟨S1, S2, R, fun v w => g1 (ν₁ v) = ν₁ w, fun v w => g2 (ν₂ v) = ν₂ w, W1, W2,
      ⟨fun a ha => ha.1, fun a ha => ha.1, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact homC_of_isHom hW h1 h3 hq1 hI1 hC1 (fun a ha => atom1_sym hW ha) hg1
    · exact homC_of_isHom hW h2 h3 hq2 hI2 hC2 (fun a ha => atom2_sym hW ha) hg2
    · intro v w w' e e'
      exact h1 (e.symm.trans e')
    · intro v v' w e e'
      exact h2 (ρ.injective (e.trans e'.symm))
    · intro p v w hp hv hw
      have e2 := lr_some hW hq2.1 hp hv
      have e1 := lr_some hW hq1.1 hp hw
      rw [← hans, List.getElem?_map, e2, Option.map_some, Option.some_inj] at e1
      exact e1
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro a ⟨⟨-, f, hf, hfa⟩, hun⟩
        have hfD : f ∈ D := by
          show f ∈ symmDiff C₁ (mapInst ρ C₂)
          rw [symmDiff_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
          refine Or.inl ⟨hf, fun hm => hun ?_⟩
          obtain ⟨g, hg, hgf⟩ := (hmapI f).mp hm
          obtain ⟨b, hb, hgb⟩ := (hC2 g).mp hg
          exact ⟨b, hb, (hRm a b f g hfa hgb).mp hgf⟩
        exact ⟨_, (ι ⟨f, hfD⟩).2, f, hfD, hfa, rfl⟩
      · rintro b ⟨⟨-, g, hg, hgb⟩, hun⟩
        have hgD : (g.1, g.2.map ρ) ∈ D := by
          show _ ∈ symmDiff C₁ (mapInst ρ C₂)
          rw [symmDiff_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
          refine Or.inr ⟨(hmapI _).mpr ⟨g, hg, rfl⟩, fun hm => hun ?_⟩
          obtain ⟨a, ha, hfa⟩ := (hC1 _).mp hm
          exact ⟨a, ha, (hRm a b _ g hfa hgb).mp rfl⟩
        exact ⟨_, (ι ⟨_, hgD⟩).2, g, hgD, hgb, rfl⟩
      · rintro a a' e - - ⟨f, hf, hfa, rfl⟩ ⟨f', hf', hfa', he⟩
        have := Subtype.ext_iff.mp (ι.injective (Subtype.ext he))
        exact hEq1 a a' f f' hfa hfa' this.symm
      · rintro b b' e - - ⟨g, hg, hgb, rfl⟩ ⟨g', hg', hgb', he⟩
        have := Subtype.ext_iff.mp (ι.injective (Subtype.ext he))
        simp only [Prod.mk.injEq] at this
        have hgg : g = g' := Prod.ext this.1.symm
          ((List.map_injective_iff.mpr ρ.injective) this.2.symm)
        exact hEq2 b b' g g' hgb hgb' hgg
      · rintro a b e ⟨-, hun⟩ ⟨⟨hb2, g, hg, hgb'⟩, -⟩ ⟨f, hf, hfa, rfl⟩ ⟨g', hg', hgb, he⟩
        have := Subtype.ext_iff.mp (ι.injective (Subtype.ext he))
        exact hun ⟨b, ⟨hb2, g, hg, hgb'⟩, (hRm a b f g' hfa hgb).mp this⟩
    · intro H1 H2
      exact ⟨(core_iff hW h1 h3 hq1 hC1 hS1).mp hcore1 H1,
        (core_iff hW h2 h3 hq2 hC2 hS2).mp hcore2 H2⟩
  · rintro ⟨S1, S2, R, G1, G2, W1, W2, ⟨hS1a, hS2a, hG1, hG2, hRF, hRI, hRans, hcount⟩, hcores⟩
    have hS1 : ∀ a, S1 a → ∃ s, EDSym a s := fun a ha => atom1_sym hW (hS1a a ha)
    have hS2 : ∀ a, S2 a → ∃ s, EDSym a s := fun a ha => atom2_sym hW (hS2a a ha)
    set C₁ := (Finset.univ.filter S1).image (rfact ν₁ τ)
    set C₂ := (Finset.univ.filter S2).image (rfact ν₂ τ)
    have hC1 : ∀ f, f ∈ C₁ ↔ ∃ a, S1 a ∧ FactRead ν₁ τ a f := image_char hW hS1 h3
    have hC2 : ∀ f, f ∈ C₂ ↔ ∃ a, S2 a ∧ FactRead ν₂ τ a f := image_char hW hS2 h3
    obtain ⟨ρ, hρ⟩ := exists_perm_of_rel h1 h2 hRF hRI
    have hRm : ∀ a b f g, FactRead ν₁ τ a f → FactRead ν₂ τ b g →
        ((g.1, g.2.map ρ) = f ↔ Match R b a) := fun a b f g hf hg =>
      (map_eq_iff hW h3 hg hf ρ).trans (match_congr fun z y => (hρ z y).symm)
    have hsub1 : C₁ ⊆ canonInst x.q1 := fun f hf => by
      obtain ⟨a, ha, hfa⟩ := (hC1 f).mp hf
      exact (hI1 f).mpr ⟨a, hS1a a ha, hfa⟩
    have hsub2 : C₂ ⊆ canonInst x.q2 := fun f hf => by
      obtain ⟨a, ha, hfa⟩ := (hC2 f).mp hf
      exact (hI2 f).mpr ⟨a, hS2a a ha, hfa⟩
    have hmapI : ∀ f, f ∈ mapInst ρ C₂ ↔ ∃ g ∈ C₂, (g.1, g.2.map ρ) = f := fun f => by
      simp [mapInst]
    refine ⟨C₁, C₂, ρ,
      ⟨hsub1, (core_iff hW h1 h3 hq1 hC1 hS1).mpr fun H => (hcores H H).1,
        ⟨_, isHom_of_homC hW h1 h3 hq1 hI1 hC1 hS1 hG1⟩,
        ⟨id, fun f hf => by simpa using hsub1 hf, by simp⟩⟩,
      ⟨hsub2, (core_iff hW h2 h3 hq2 hC2 hS2).mpr fun H => (hcores H H).2,
        ⟨_, isHom_of_homC hW h2 h3 hq2 hI2 hC2 hS2 hG2⟩,
        ⟨id, fun f hf => by simpa using hsub2 hf, by simp⟩⟩, ?_, ?_⟩
    · refine List.ext_getElem? fun k => ?_
      rw [List.getElem?_map]
      cases hk : x.q2.answerVars[k]? with
      | some m =>
        obtain ⟨p, v, hp, rfl, hv, rfl⟩ := (hq2.1 _ _).mp hk
        obtain ⟨w, hw⟩ := (hWc.2.2.2.2.2 p hp).mpr ⟨v, hv⟩
        rw [Option.map_some, lr_some hW hq1.1 hp hw, (hρ v w).mp (hRans p v w hp hv hw)]
      | none =>
        rw [Option.map_none]
        symm
        by_contra hne
        obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne
        obtain ⟨p, w, hp, rfl, hw, -⟩ := (hq1.1 _ _).mp hm
        obtain ⟨v, hv⟩ := (hWc.2.2.2.2.2 p hp).mp ⟨w, hw⟩
        rw [lr_some hW hq2.1 hp hv] at hk
        cases hk
    · rw [hbnd]
      have hex : ∀ f ∈ symmDiff C₁ (mapInst ρ C₂), ∃ e, EDBnd e ∧
          ((∃ a, Unm1 S1 S2 R a ∧ FactRead ν₁ τ a f ∧ W1 a e) ∨
            (∃ b g, Unm2 S1 S2 R b ∧ FactRead ν₂ τ b g ∧ (g.1, g.2.map ρ) = f ∧ W2 b e)) := by
        intro f hf
        rw [symmDiff_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hf
        rcases hf with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
        · obtain ⟨a, ha, hfa⟩ := (hC1 f).mp hf1
          have hun : Unm1 S1 S2 R a := ⟨ha, fun ⟨b, hb, hm⟩ => hf2 (by
            obtain ⟨g, hg⟩ := exists_factRead hW ν₂ τ (hS2 b hb)
            exact (hmapI f).mpr ⟨g, (hC2 g).mpr ⟨b, hb, hg⟩, (hRm a b f g hfa hg).mpr hm⟩)⟩
          obtain ⟨e, he, hw⟩ := hcount.1 a hun
          exact ⟨e, he, Or.inl ⟨a, hun, hfa, hw⟩⟩
        · obtain ⟨g, hg, rfl⟩ := (hmapI f).mp hf1
          obtain ⟨b, hb, hgb⟩ := (hC2 g).mp hg
          have hun : Unm2 S1 S2 R b := ⟨hb, fun ⟨a, ha, hm⟩ => hf2 (by
            obtain ⟨f', hf'⟩ := exists_factRead hW ν₁ τ (hS1 a ha)
            rw [(hRm a b f' g hf' hgb).mpr hm]
            exact (hC1 f').mpr ⟨a, ha, hf'⟩)⟩
          obtain ⟨e, he, hw⟩ := hcount.2.1 b hun
          exact ⟨e, he, Or.inr ⟨b, g, hun, hgb, rfl, hw⟩⟩
      rcases isEmpty_or_nonempty A with hA | hA
      · have h0 : C₁ = ∅ ∧ C₂ = ∅ := by simp [C₁, C₂, Finset.univ_eq_empty]
        simp [h0.1, h0.2, mapInst]
      choose! E hE using hex
      refine Finset.card_le_card_of_injOn E (fun f hf => by simp [(hE f hf).1]) ?_
      intro f hf f' hf' hee
      have hf1 := (hE f hf).2
      have hf2 := (hE f' hf').2
      rw [hee] at hf1
      rcases hf1 with ⟨a, hua, hfa, hwa⟩ | ⟨b, g, hub, hgb, rfl, hwb⟩ <;>
        rcases hf2 with ⟨a', hua', hfa', hwa'⟩ | ⟨b', g', hub', hgb', rfl, hwb'⟩
      · have hm := hcount.2.2.1 a a' _ hua hua' hwa hwa'
        simpa using (map_eq_iff hW h3 hfa hfa' id).mpr (match_mono (fun y z h => by simp [h]) hm)
      · exact (hcount.2.2.2.2 a b' _ hua hub' hwa hwb').elim
      · exact (hcount.2.2.2.2 a' b _ hua' hub hwa' hwb).elim
      · have hm := hcount.2.2.2.1 b b' _ hub hub' hwb hwb'
        have : g = g' := by
          simpa using (map_eq_iff hW h3 hgb hgb' id).mpr (match_mono (fun y z h => by simp [h]) hm)
        rw [this]

end Main

end EDMem
