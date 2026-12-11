import Proof.Mem.Equiv

/-!
# From the certificate to `AbsYes`
-/

set_option linter.unusedSectionVars false

namespace EDF.Mem
open Problem Spec FirstOrder Language

variable {A : Type} [L.Structure A] [Finite A] (hwf : WFCore A)
include hwf

theorem presents_length {V W : Type} {s s' : A} {R : A → V → Prop} {R' : A → W → Prop}
    {f : GAtom V} {f' : GAtom W} (hf : Presents s R f) (hf' : Presents s' R' f')
    (hdom : ∀ m, (∃ v, R m v) ↔ (∃ w, R' m w)) : f.2.length = f'.2.length := by
  have key : ∀ i : ℕ, f.2[i]? = none ↔ f'.2[i]? = none := by
    intro i
    constructor
    · intro h
      cases h' : f'.2[i]? with
      | none => rfl
      | some w =>
        obtain ⟨m, rfl, hm⟩ := (hf'.2 _ w).1 h'
        obtain ⟨v, hv⟩ := (hdom m).2 ⟨w, hm⟩
        rw [(hf.2 _ v).2 ⟨m, rfl, hv⟩] at h; cases h
    · intro h
      cases h' : f.2[i]? with
      | none => rfl
      | some v =>
        obtain ⟨m, rfl, hm⟩ := (hf.2 _ v).1 h'
        obtain ⟨w, hw⟩ := (hdom m).1 ⟨v, hm⟩
        rw [(hf'.2 _ w).2 ⟨m, rfl, hw⟩] at h; cases h
  have h1 := (key f.2.length).1 (List.getElem?_eq_none_iff.2 le_rfl)
  have h2 := (key f'.2.length).2 (List.getElem?_eq_none_iff.2 le_rfl)
  rw [List.getElem?_eq_none_iff] at h1 h2
  omega

variable (hnb : ∀ a : A, ¬ EFBad a)
  {q0 : A} (hq0 : EFEx q0 ∧ EFQuery q0) {t0 : List A} (ht0 : RepTupB q0 t0)
include hnb hq0 ht0

theorem arity_Q {C1 : A → Prop} {D : QData A} (hS : D.Struct C1) :
    ∀ f ∈ (sysQ D).atoms, ∃ (e : A) (g : GAtom A), EFEx e ∧ g ∈ FactsB e ∧ g.1 = f.1 ∧
      g.2.length = f.2.length := by
  rintro f ⟨a | b, hx, hpf⟩
  · obtain ⟨e, he, -, hfa⟩ := hS.1 a (hS.2.1 a hx)
    obtain ⟨-, -, -, g, hg⟩ := fact_good hwf hnb hfa he
    refine ⟨e, g, he, ?_, hg.1.trans hpf.1.symm, presents_length hwf hg hpf ?_⟩
    · rw [← atoms_sysEx hwf hnb he]; exact ⟨a, hfa, hg⟩
    · intro m
      exact ⟨fun ⟨w, hw⟩ => ⟨_, w, hw, rfl⟩, fun ⟨_, w, hw, _⟩ => ⟨w, hw⟩⟩
  · obtain ⟨s, hs, e, a₀, he, hfa, hsa, hdom⟩ := hS.2.2.2.1 b hx
    obtain ⟨-, -, -, g, hg⟩ := fact_good hwf hnb hfa he
    have hsb : symN D b = s := symN_of hwf hnb hq0 ht0 hS hx hs
    refine ⟨e, g, he, ?_, ?_, presents_length hwf hg hpf ?_⟩
    · rw [← atoms_sysEx hwf hnb he]; exact ⟨a₀, hfa, hg⟩
    · rw [hg.1, symOf_eq hwf hsa]
      exact (hpf.1.trans (congrArg rk hsb)).symm
    · intro m
      rw [← hdom m]
      exact ⟨fun ⟨t, ht⟩ => ⟨_, t, ht, rfl⟩, fun ⟨_, t, ht, _⟩ => ⟨t, ht⟩⟩

open Classical in
theorem count_le {C1 : A → Prop} {D : QData A} (hS : D.Struct C1) {I1 : A → A → Prop}
    (hc : D.CountOK C1 I1) (C₁ : Finset (GAtom A)) (hC₁ : (↑C₁ : Set (GAtom A)) = (sysC1 C1).atoms)
    (Q : Finset (GAtom (A ⊕ ℕ))) (hQ : (↑Q : Set (GAtom (A ⊕ ℕ))) = (sysQ D).atoms) :
    (symmDiff (C₁.image (gmap Sum.inl)) Q).card ≤ boundB A := by
  have : Fintype A := Fintype.ofFinite A
  let SC := Finset.univ.filter fun a : A => C1 a ∧ ¬ D.M a
  let SN := Finset.univ.filter fun b : A => D.New b
  let atomOf : A → GAtom A := fun a =>
    if h : ∃ f, Presents (symOf a) (fun m w => EFArg a m w) f then Classical.choose h else (0, [])
  have hatomOf : ∀ a, C1 a → Presents (symOf a) (fun m w => EFArg a m w) (atomOf a) := by
    intro a ha
    obtain ⟨-, -, -, f, hf⟩ := qf_good hwf hnb (hS.1 a ha)
    have hx : ∃ f, Presents (symOf a) (fun m w => EFArg a m w) f := ⟨f, hf⟩
    simp only [atomOf, dite_eq_left hx]
    exact Classical.choose_spec hx
  let atomN : A → GAtom (A ⊕ ℕ) := fun b =>
    if h : ∃ f, Presents (symN D b) (relN D b) f then Classical.choose h else (0, [])
  have hatomN : ∀ b, D.New b → Presents (symN D b) (relN D b) (atomN b) := by
    intro b hb
    obtain ⟨-, -, -, f, hf⟩ := good_sysQ hwf hnb hS (Sum.inr b) hb
    have hx : ∃ f, Presents (symN D b) (relN D b) f := ⟨f, hf⟩
    simp only [atomN, dite_eq_left hx]
    exact Classical.choose_spec hx
  have h1 : C₁.image (gmap Sum.inl) \ Q ⊆ SC.image (fun a => gmap Sum.inl (atomOf a)) := by
    intro f hf
    obtain ⟨hf1, hf2⟩ := Finset.mem_sdiff.1 hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf1
    have hg' : g ∈ (sysC1 C1).atoms := by rw [← hC₁]; exact hg
    obtain ⟨a, ha, hpa⟩ := hg'
    have := presents_unique hpa (hatomOf a ha)
    subst this
    refine Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, fun hm => hf2 ?_⟩, rfl⟩
    rw [← Finset.mem_coe, hQ]
    exact ⟨Sum.inl a, hm, presents_map Sum.inl (hatomOf a ha)⟩
  have h2 : Q \ C₁.image (gmap Sum.inl) ⊆ SN.image atomN := by
    intro f hf
    obtain ⟨hf1, hf2⟩ := Finset.mem_sdiff.1 hf
    have hf1' : f ∈ (sysQ D).atoms := by rw [← hQ]; exact hf1
    obtain ⟨a | b, hx, hpf⟩ := hf1'
    · exfalso
      refine hf2 (Finset.mem_image.2 ⟨atomOf a, ?_, ?_⟩)
      · rw [← Finset.mem_coe, hC₁]; exact ⟨a, hS.2.1 a hx, hatomOf a (hS.2.1 a hx)⟩
      · exact presents_unique (presents_map Sum.inl (hatomOf a (hS.2.1 a hx))) hpf
    · exact Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩,
        presents_unique (hatomN b hx) hpf⟩
  have hsd : symmDiff (C₁.image (gmap Sum.inl)) Q ⊆
      (C₁.image (gmap Sum.inl) \ Q) ∪ (Q \ C₁.image (gmap Sum.inl)) := by
    intro f hf
    rw [Finset.mem_symmDiff] at hf
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h1, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h1, h2⟩)
  -- the injection into the bound elements
  let φ : A ⊕ A → A := fun z => match z with
    | Sum.inl a => if h : ∃ b, I1 a b then Classical.choose h else a
    | Sum.inr b => b
  have hφ : ∀ a ∈ SC, I1 a (φ (Sum.inl a)) := by
    intro a ha
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha
    have hx := hc.1 a h1 h2
    simp only [φ, dite_eq_left hx]; exact Classical.choose_spec hx
  have hinj : Set.InjOn φ ↑(SC.disjSum SN) := by
    rintro (a | b) ha (a' | b') ha' he
    · simp only [Finset.mem_coe, Finset.inl_mem_disjSum] at ha ha'
      rw [hc.2.2 _ _ _ (hφ _ ha) (he ▸ hφ _ ha')]
    · exfalso
      simp only [Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at ha ha'
      have := (hc.2.1 _ _ (hφ _ ha)).2
      rw [he] at this
      exact this (Finset.mem_filter.1 ha').2
    · exfalso
      simp only [Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at ha ha'
      have := (hc.2.1 _ _ (hφ _ ha')).2
      rw [← he] at this
      exact this (Finset.mem_filter.1 ha).2
    · exact congrArg Sum.inr he
  have hmaps : ∀ z ∈ SC.disjSum SN, φ z ∈ Finset.univ.filter fun b : A => EFBnd b := by
    rintro (a | b) hz
    · rw [Finset.inl_mem_disjSum] at hz
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hc.2.1 _ _ (hφ a hz)).1⟩
    · rw [Finset.inr_mem_disjSum] at hz
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hS.2.2.1 b (Finset.mem_filter.1 hz).2⟩
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_disjSum] at hcard
  have hbound : boundB A = (Finset.univ.filter fun b : A => EFBnd b).card := by
    rw [boundB, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hbound]
  calc (symmDiff (C₁.image (gmap Sum.inl)) Q).card
      ≤ ((C₁.image (gmap Sum.inl) \ Q) ∪ (Q \ C₁.image (gmap Sum.inl))).card :=
        Finset.card_le_card hsd
    _ ≤ (C₁.image (gmap Sum.inl) \ Q).card + (Q \ C₁.image (gmap Sum.inl)).card :=
        Finset.card_union_le _ _
    _ ≤ SC.card + SN.card := Nat.add_le_add
        ((Finset.card_le_card h1).trans Finset.card_image_le)
        ((Finset.card_le_card h2).trans Finset.card_image_le)
    _ ≤ _ := hcard

omit hq0 ht0 in
/-- **The certificate gives a yes-instance.** -/
theorem absYes_of_absYes' : AbsYes' A → AbsYes A := by
  classical
  rintro ⟨C1, H, D, I1, P, hS, hH, hsafe, hc, hpos, hall⟩
  obtain ⟨q0, hq0e, hq0q, -⟩ := hwf.2.2.2.2.1
  have hq0 : EFEx q0 ∧ EFQuery q0 := ⟨hq0e, hq0q⟩
  obtain ⟨t0, ht0⟩ := exists_tup hwf hnb hq0e
  have : Finite (sysC1 C1).X := inferInstanceAs (Finite A)
  have : Finite (sysQ D).X := inferInstanceAs (Finite (A ⊕ A))
  have hfin1 := Sys.atoms_finite (sysC1 C1)
  have hfin2 := Sys.atoms_finite (sysQ D)
  have hC₁ : (↑hfin1.toFinset : Set (GAtom A)) = (sysC1 C1).atoms := hfin1.coe_toFinset
  have hQ : (↑hfin2.toFinset : Set (GAtom (A ⊕ ℕ))) = (sysQ D).atoms := hfin2.coe_toFinset
  let G₀ : A → T3 A → A → Prop := fun _ _ _ => True
  let K₀ : A → A → Prop := fun _ _ => True
  let KQ₀ : T3 A → T3 A → Prop := fun _ _ => True
  refine ⟨q0, t0, hfin1.toFinset, hfin2.toFinset, hq0e, hq0q, ht0, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hC₁, ← atoms_sysEx_q0 hwf hnb hq0 ht0]
    rintro f ⟨a, ha, hpf⟩
    exact ⟨a, (qf_iff hwf hnb hq0 ht0).1 (hS.1 a ha), hpf⟩
  · rw [hC₁]; exact (homH_iff hwf hnb hq0 ht0 hS.1).1 ⟨H, hH⟩
  · rw [hC₁]; exact (coreC1_iff hwf hnb hq0 ht0 hS.1).1 fun K => (hall G₀ K KQ₀).2.1
  · rw [hQ]; exact (coreQ_iff hwf hnb hq0 ht0 hS hsafe).1 fun KQ => (hall G₀ K₀ KQ).2.2
  · rw [hQ]; exact (safe_iff hwf hnb hq0 ht0 hS).1 hsafe
  · intro f hf
    rw [← Finset.mem_coe, hQ] at hf
    exact arity_Q hwf hnb hq0 ht0 hS f hf
  · exact count_le hwf hnb hq0 ht0 hS hc _ hC₁ _ hQ
  · intro e t he ht
    rw [hQ]
    exact (homE_iff hwf hnb hq0 ht0 hS hsafe he.1 ht).1 ⟨P e, hpos e he⟩
  · intro e t he ht hh
    rw [hQ] at hh
    obtain ⟨g, hg⟩ := (homE_iff hwf hnb hq0 ht0 hS hsafe he.1 ht).2 hh
    exact (hall (fun _ => g) K₀ KQ₀).1 e he hg

end EDF.Mem
