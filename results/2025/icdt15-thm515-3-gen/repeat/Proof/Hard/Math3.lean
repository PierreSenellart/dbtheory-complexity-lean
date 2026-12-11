import Proof.Hard.Math2

/-!
# The converse direction, and the final characterization
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Hard

open Problem

variable {A : Type}

namespace QData

open Classical

variable {D : QData A}

/-- A small fitting query of the language contains an atom of every class. -/
theorem forced (hD : D.Good) {p : CQ} (hp : InLanguage D.inst p)
    (hf : Fits p D.inst.pos D.inst.neg) (hc : (canonicalFacts p).card ≤ D.d)
    {κ : Cls A} (hκ : κ ∈ D.cls) : ∃ α ∈ p.body, α.1 ∈ D.symsOf κ := by
  by_contra hno
  push Not at hno
  rw [inLanguage_iff] at hp
  have hpos := hf.1 D.posEx (by simp [inst])
  change Answers _ _ [] at hpos
  rw [answers_bool hp.1] at hpos
  obtain ⟨h, hh⟩ := hpos
  let S := (canonicalFacts p).filter (fun α => α.1 = sR)
  have hS : ∀ α ∈ S, ∃ u v e, α = (sR, [u, v]) ∧ h u = pi e ∧ h v = pi (e + 1) := by
    intro α hα
    simp only [S, Finset.mem_filter, mem_canonicalFacts] at hα
    obtain ⟨u, v, he⟩ := atom_pair (hp.2 α hα.1).2
    have h1 := hh α hα.1
    rw [he, renameAtom_pair, List.mem_toFinset, mem_posEx] at h1
    rcases h1 with ⟨κ', -, h1⟩ | h1
    · have := (pf_sym h1).1
      simp only [hα.2] at this
      exact absurd this (sR_not_mem_symsOf κ')
    · obtain ⟨e, -, he'⟩ := mem_pathF.mp h1
      simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he'
      exact ⟨u, v, e, by rw [he, hα.2], he'.2.1, he'.2.2⟩
  have hScard : S.card ≤ D.d := (Finset.card_filter_le _ _).trans hc
  obtain ⟨g0, -, hg0⟩ := path_compress S hS hScard
  let g : ℕ → ℕ := fun u => if ∃ α ∈ S, u ∈ α.2 then g0 u else mM
  apply (hf.2 (D.forceNeg κ) (by
    simp only [inst, List.mem_cons, List.mem_map]; exact Or.inr ⟨κ, hκ, rfl⟩))
  change Answers _ _ []
  rw [answers_bool hp.1]
  refine ⟨g, fun α hα => ?_⟩
  rw [List.mem_toFinset, mem_forceNeg]
  by_cases hR : α.1 = sR
  · right
    have hαS : α ∈ S := by simp [S, mem_canonicalFacts, hα, hR]
    have : renameAtom g α = renameAtom g0 α := by
      simp only [renameAtom, Prod.mk.injEq, true_and]
      apply List.map_congr_left
      intro u hu
      simp only [g]
      rw [if_pos ⟨α, hαS, hu⟩]
    rw [this]; exact hg0 α hαS
  · left
    obtain ⟨u, v, he⟩ := atom_pair (hp.2 α hα).2
    have hs := (hp.2 α hα).1
    simp only [syms, List.mem_cons, hR, false_or, List.mem_flatMap] at hs
    obtain ⟨κ', hκ', hs⟩ := hs
    have hne : κ' ≠ κ := by rintro rfl; exact hno α hα hs
    have h1 := hh α hα
    rw [List.mem_toFinset] at h1
    have h1' := posEx_sym hD h1 (by rw [renameAtom_fst]; exact hs)
    have hnames := pf_names h1'
    have hnot : ∀ w ∈ α.2, ¬ ∃ β ∈ S, w ∈ β.2 := by
      rintro w hw ⟨β, hβ, hwβ⟩
      obtain ⟨u', v', e, rfl, hu', hv'⟩ := hS β hβ
      have hw' : h w ∈ (renameAtom h α).2 := by
        simp only [renameAtom, List.mem_map]; exact ⟨w, hw, rfl⟩
      obtain ⟨j, l, hjl⟩ := hnames _ hw'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwβ
      rcases hwβ with rfl | rfl
      · exact pi_ne_nm_un e j l (hu' ▸ hjl)
      · exact pi_ne_nm_un (e + 1) j l (hv' ▸ hjl)
    have : renameAtom g α = (α.1, [mM, mM]) := by
      rw [he] at hnot ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hnot
      simp only [renameAtom, List.map_cons, List.map_nil, g, if_neg hnot.1, if_neg hnot.2]
    rw [this]
    simp only [mf, List.mem_flatMap]
    refine ⟨κ', hκ', ?_⟩
    rw [if_neg hne, List.mem_map]
    exact ⟨_, hs, rfl⟩

/-- The direction `small fitting query → ∃ ν0 ∀ ν1 ¬ cnf`. -/
theorem of_small_fit (hD : D.Good) {p : CQ} (hp : InLanguage D.inst p)
    (hf : Fits p D.inst.pos D.inst.neg) (hc : (canonicalFacts p).card ≤ D.d) :
    ∃ ν0 : A → Prop, ∀ ν1, ¬ D.cnf ν0 ν1 := by
  have hfor := fun κ (hκ : κ ∈ D.cls) => forced hD hp hf hc hκ
  choose f hf1 hf2 using hfor
  -- every atom is the forced atom of its class
  let F : Cls A → Atom := fun κ => if hκ : κ ∈ D.cls then f κ hκ else (0, [])
  have hFinj : Set.InjOn F (D.cls.toFinset : Set (Cls A)) := by
    intro κ hκ κ' hκ' heq
    simp only [Finset.mem_coe, List.mem_toFinset] at hκ hκ'
    simp only [F, dif_pos hκ, dif_pos hκ'] at heq
    have h1 := hf2 κ hκ
    rw [heq] at h1
    exact symsOf_inj hD h1 (hf2 κ' hκ')
  have himg : D.cls.toFinset.image F = canonicalFacts p := by
    apply Finset.eq_of_subset_of_card_le
    · intro α hα
      simp only [Finset.mem_image, List.mem_toFinset] at hα
      obtain ⟨κ, hκ, rfl⟩ := hα
      simp only [F, dif_pos hκ]
      exact mem_canonicalFacts.mpr (hf1 κ hκ)
    · rw [Finset.card_image_of_injOn hFinj, card_cls hD]; exact hc
  have hall : ∀ α ∈ p.body, ∃ κ, ∃ hκ : κ ∈ D.cls, α = f κ hκ := by
    intro α hα
    have := mem_canonicalFacts.mpr hα
    rw [← himg, Finset.mem_image] at this
    obtain ⟨κ, hκ, rfl⟩ := this
    rw [List.mem_toFinset] at hκ
    exact ⟨κ, hκ, by simp [F, dif_pos hκ]⟩
  have huniq : ∀ α ∈ p.body, ∀ β ∈ p.body, ∀ κ, α.1 ∈ D.symsOf κ → β.1 ∈ D.symsOf κ → α = β := by
    intro α hα β hβ κ h1 h2
    obtain ⟨κ1, hκ1, rfl⟩ := hall α hα
    obtain ⟨κ2, hκ2, rfl⟩ := hall β hβ
    have e1 := symsOf_inj hD (hf2 κ1 hκ1) h1
    have e2 := symsOf_inj hD (hf2 κ2 hκ2) h2
    subst e1; subst e2; rfl
  have hsym : ∀ α ∈ p.body, ∃ κ ∈ D.cls, α.1 ∈ D.symsOf κ := by
    intro α hα
    obtain ⟨κ, hκ, rfl⟩ := hall α hα
    exact ⟨κ, hκ, hf2 κ hκ⟩
  refine ⟨fun x => ∃ α ∈ p.body, α.1 = D.sT x, fun ν1 hcnf => ?_⟩
  set ν0 : A → Prop := fun x => ∃ α ∈ p.body, α.1 = D.sT x with hν0
  rw [inLanguage_iff] at hp
  have hpos := hf.1 D.posEx (by simp [inst])
  change Answers _ _ [] at hpos
  rw [answers_bool hp.1] at hpos
  obtain ⟨h, hh⟩ := hpos
  -- the occurrence picked by each clause
  have hpick : ∀ c, D.cl c → ∃ o ∈ D.occs c,
      (∀ x, o = Occ.p x false → ν0 x) ∧ (∀ x, o = Occ.p x true → ν1 x) ∧
        (∀ x, o = Occ.n x → ¬ D.val ν0 ν1 x) := by
    intro c hc
    obtain ⟨x, hx⟩ := hcnf c hc
    rcases hx with ⟨hpx, (⟨hb, hv⟩ | ⟨hb, hv⟩)⟩ | ⟨hnx, hv⟩
    · refine ⟨Occ.p x false, (mem_occs hD).mpr (Or.inl ⟨x, rfl, hpx, hb⟩), ?_, ?_, ?_⟩ <;>
        intro y hy <;> simp at hy
      exact hy ▸ hv
    · refine ⟨Occ.p x true, (mem_occs hD).mpr (Or.inr (Or.inl ⟨x, rfl, hpx, hb⟩)), ?_, ?_, ?_⟩ <;>
        intro y hy <;> simp at hy
      exact hy ▸ hv
    · refine ⟨Occ.n x, (mem_occs hD).mpr (Or.inr (Or.inr ⟨x, rfl, hnx⟩)), ?_, ?_, ?_⟩ <;>
        intro y hy <;> simp at hy
      exact hy ▸ hv
  choose pick hpick1 hpick2 using hpick
  -- the map from the full gadget to the main negative example
  let σ : ℕ → ℕ := fun w =>
    if w = pK then nA
    else if hz : ∃ x, w = D.pZ x then (if ν0 hz.choose then nOne else nZero)
    else if hw : ∃ y, w = D.pW y then (if ν1 hw.choose then nOne else nZero)
    else if hu : ∃ c, w = D.pU c ∧ D.cl c then D.occNm hu.choose (pick hu.choose hu.choose_spec.2)
    else 0
  have pZ_ne_pK : ∀ x, D.pZ x ≠ pK := fun x => nm_un_ne' (by decide)
  have pW_ne_pK : ∀ x, D.pW x ≠ pK := fun x => nm_un_ne' (by decide)
  have pU_ne_pK : ∀ x, D.pU x ≠ pK := fun x => nm_un_ne' (by decide)
  have pW_ne_pZ : ∀ x y, D.pW x ≠ D.pZ y := fun x y => nm_un_ne (by decide)
  have pU_ne_pZ : ∀ x y, D.pU x ≠ D.pZ y := fun x y => nm_un_ne (by decide)
  have pU_ne_pW : ∀ x y, D.pU x ≠ D.pW y := fun x y => nm_un_ne (by decide)
  have pZ_inj : ∀ x y, D.pZ x = D.pZ y → x = y := fun x y e => (nm2_inj hD e).2
  have pW_inj : ∀ x y, D.pW x = D.pW y → x = y := fun x y e => (nm2_inj hD e).2
  have pU_inj : ∀ x y, D.pU x = D.pU y → x = y := fun x y e => (nm2_inj hD e).2
  have σK : σ pK = nA := by simp [σ]
  have σZ : ∀ x, σ (D.pZ x) = if ν0 x then nOne else nZero := by
    intro x
    have hz : ∃ y, D.pZ x = D.pZ y := ⟨x, rfl⟩
    simp only [σ, if_neg (pZ_ne_pK x), dif_pos hz]
    rw [← pZ_inj _ _ hz.choose_spec]
  have σW : ∀ y, σ (D.pW y) = if ν1 y then nOne else nZero := by
    intro y
    have hz : ¬ ∃ x, D.pW y = D.pZ x := fun ⟨x, e⟩ => pW_ne_pZ _ _ e
    have hw : ∃ y', D.pW y = D.pW y' := ⟨y, rfl⟩
    simp only [σ, if_neg (pW_ne_pK y), dif_neg hz, dif_pos hw]
    rw [← pW_inj _ _ hw.choose_spec]
  have σU : ∀ c (hc : D.cl c), σ (D.pU c) = D.occNm c (pick c hc) := by
    intro c hc
    have hz : ¬ ∃ x, D.pU c = D.pZ x := fun ⟨x, e⟩ => pU_ne_pZ _ _ e
    have hw : ¬ ∃ x, D.pU c = D.pW x := fun ⟨x, e⟩ => pU_ne_pW _ _ e
    have hu : ∃ c', D.pU c = D.pU c' ∧ D.cl c' := ⟨c, rfl, hc⟩
    simp only [σ, if_neg (pU_ne_pK c), dif_neg hz, dif_neg hw, dif_pos hu]
    have aux : ∀ c' (e : c = c') (hc' : D.cl c'), D.occNm c' (pick c' hc') =
        D.occNm c (pick c hc) := by
      rintro c' rfl hc'; rfl
    exact aux _ (pU_inj _ _ hu.choose_spec.1) _
  -- the composite is a homomorphism into the main negative example
  apply hf.2 D.mainNeg (by simp [inst])
  change Answers _ _ []
  rw [answers_bool hp.1]
  refine ⟨σ ∘ h, fun α hα => ?_⟩
  rw [renameAtom_comp, List.mem_toFinset, mem_mainNeg]
  left
  obtain ⟨κ, hκ, hs⟩ := hsym α hα
  refine ⟨κ, hκ, ?_⟩
  have h1 := posEx_sym hD (List.mem_toFinset.mp (hh α hα)) (by rw [renameAtom_fst]; exact hs)
  have hok := (mem_cls hD).mp hκ
  cases κ with
  | K c =>
    simp only [pf, List.mem_singleton] at h1
    rw [h1, renameAtom_pair, σK, σU c hok, nf_K hD]
    exact ⟨_, hpick1 c hok, rfl, rfl⟩
  | E b c x =>
    cases b with
    | false =>
      simp only [pf, List.mem_singleton] at h1
      rw [h1, renameAtom_pair, σZ, σU c hok.1, nf_E hD]
      refine ⟨_, hpick1 c hok.1, rfl, ?_⟩
      rw [mem_allowed]
      obtain ⟨hp1, -, hp3⟩ := hpick2 c hok.1
      by_cases h0 : ν0 x
      · refine Or.inl ⟨fun he => hp3 x he (Or.inl ⟨hok.2, h0⟩), by simp [h0]⟩
      · refine Or.inr ⟨fun he => h0 (hp1 x he), by simp [h0]⟩
    | true =>
      simp only [pf, List.mem_singleton] at h1
      rw [h1, renameAtom_pair, σW, σU c hok.1, nf_E hD]
      refine ⟨_, hpick1 c hok.1, rfl, ?_⟩
      rw [mem_allowed]
      obtain ⟨-, hp2, hp3⟩ := hpick2 c hok.1
      by_cases h0 : ν1 x
      · refine Or.inl ⟨fun he => hp3 x he (Or.inr ⟨hok.2, h0⟩), by simp [h0]⟩
      · refine Or.inr ⟨fun he => h0 (hp2 x he), by simp [h0]⟩
  | X x =>
    simp only [pf, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h1
    rcases h1 with h1 | h1
    · have hT : ν0 x := ⟨α, hα, by rw [← renameAtom_fst h α, h1]⟩
      rw [h1, renameAtom_pair, σZ, σK, if_pos hT, nf_T hD]
      exact ⟨rfl, rfl⟩
    · have hF : ¬ ν0 x := by
        rintro ⟨β, hβ, hβs⟩
        have hαs : α.1 = D.sF x := by rw [← renameAtom_fst h α, h1]
        have := huniq α hα β hβ (Cls.X x) (by simp [symsOf, hαs]) (by simp [symsOf, hβs])
        rw [this, hβs] at hαs
        exact sT_ne_sF _ _ hαs
      rw [h1, renameAtom_pair, σZ, σK, if_neg hF, nf_F hD]
      exact ⟨rfl, rfl⟩

/-! ### The final characterization -/

theorem wellFormed_inst (hD : D.Good) : WellFormed D.inst := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inLanguage_iff]
    refine ⟨rfl, fun α hα => ?_⟩
    simp only [inst, qmax, List.mem_map] at hα
    obtain ⟨s, hs, rfl⟩ := hα
    exact ⟨by simpa [syms] using hs, rfl⟩
  · intro α hα β hβ _
    rw [(annotated_ok hα).2, (annotated_ok hβ).2]
  · intro e he
    simp only [List.mem_append] at he
    rcases he with he | he
    · simp only [inst, List.mem_singleton] at he; subst he; rfl
    · rw [neg_tuple he]; rfl

theorem small_fit_iff (hD : D.Good) :
    (∃ p, InLanguage D.inst p ∧ Fits p D.inst.pos D.inst.neg ∧ (canonicalFacts p).card ≤ D.d) ↔
      ∃ ν0 : A → Prop, ∀ ν1, ¬ D.cnf ν0 ν1 := by
  constructor
  · rintro ⟨p, hp, hf, hc⟩; exact of_small_fit hD hp hf hc
  · rintro ⟨ν0, hν⟩; exact small_fit_of hD hν

theorem isYes_iff (hD : D.Good) : IsYes D.inst ↔ D.Sat := by
  have hed : ∀ p, InLanguage D.inst p → GenCandidate D.inst p →
      editDist D.qmax p = (canonicalFacts D.qmax).card + mc p := by
    intro p hp hg
    exact editDist_qmax ((inLanguage_iff.mp hp).1) (irr_of_fits hp hg.1)
  have key : (∃ p'', InLanguage D.inst p'' ∧ GenCandidate D.inst p'' ∧
      ProxLt D.inst.query p'' D.inst.candidate) ↔
      ∃ p, InLanguage D.inst p ∧ Fits p D.inst.pos D.inst.neg ∧
        (canonicalFacts p).card ≤ D.d := by
    constructor
    · rintro ⟨p, hp, hg, hlt⟩
      have hlt' : editDist D.qmax p < editDist D.qmax D.cand := by
        unfold ProxLt ProxLe at hlt
        change editDist D.qmax p ≤ editDist D.qmax D.cand ∧
          ¬ editDist D.qmax D.cand ≤ editDist D.qmax p at hlt
        omega
      rw [hed p hp hg, editDist_cand] at hlt'
      obtain ⟨C, hC, hCc⟩ := exists_core_card p
      obtain ⟨h1, h2, h3⟩ := core_query hC hp
      exact ⟨_, h1, h2.mp hg.1, by omega⟩
    · rintro ⟨p, hp, hf, hc⟩
      refine ⟨p, hp, ⟨hf, contained_of_inLanguage hp⟩, ?_⟩
      have hg : GenCandidate D.inst p := ⟨hf, contained_of_inLanguage hp⟩
      have h1 := hed p hp hg
      have h2 := (editDist_cand (D := D))
      have h3 := mc_le_card p
      unfold ProxLt ProxLe
      change editDist D.qmax p ≤ editDist D.qmax D.cand ∧ ¬ editDist D.qmax D.cand ≤ editDist D.qmax p
      omega
  unfold IsYes IsEditDistGeneralization
  rw [key, small_fit_iff hD]
  have hw := wellFormed_inst hD
  constructor
  · rintro ⟨-, -, -, hno⟩ ν0
    by_contra hν
    push Not at hν
    exact hno ⟨ν0, hν⟩
  · intro hs
    refine ⟨hw, cand_inL, cand_gen hD, ?_⟩
    rintro ⟨ν0, hν⟩
    obtain ⟨ν1, h⟩ := hs ν0
    exact hν ν1 h

end QData

end Hard
