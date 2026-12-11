import Proof.MemThm

/-!
# The semantic kernel defines the problem: both directions
-/

open Problem

namespace PF

namespace MD

open WPos MP MS MF MK MM MR MT

variable {w : List Spec.Tok}

theorem off_eq (off : Pos w → Pos w → Prop)
    (h : ∀ i k, off i k ↔ IdxStep (fun i => lv w i = 0) (fun i => lv w i ≠ 0) off i k) : off = OffR w := by
  have := (idx_char _ _ off).mp h
  funext i k; exact propext (this i k)

theorem ix_eq (ix : Pos w → Pos w → Prop)
    (h : ∀ p k, ix p k ↔ IdxStep (fun p => IsD w 1 p) (fun j => 2 ≤ lv w j) ix p k) : ix = IxR w := by
  have := (idx_char _ _ ix).mp h
  funext p k; exact propext (this p k)

theorem off_step : ∀ i k, OffR w i k ↔ IdxStep (fun i => lv w i = 0) (fun i => lv w i ≠ 0) (OffR w) i k :=
  (idx_char _ _ (OffR w)).mpr fun _ _ => Iff.rfl

theorem ix_step : ∀ p k, IxR w p k ↔ IdxStep (fun p => IsD w 1 p) (fun j => 2 ≤ lv w j) (IxR w) p k :=
  (idx_char _ _ (IxR w)).mpr fun _ _ => Iff.rfl

/-- The empty relations of the second round. -/
def r₂₀ (w : List Spec.Tok) : R₂ w :=
  ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False, fun _ => False, fun _ => False,
    fun _ _ => False, fun _ _ _ => False, fun _ _ => False, fun _ _ _ => False⟩

theorem C_ex (rc : Pos w → Prop) :
    (famPQ (CFams rc) (HQL w)).ex = ((famPQ (CFams rc) (HQL w)).atoms, (qq w).head) := by
  rw [qq_head]; rfl

theorem Q_ex (Fs : List (Fam w)) :
    (famPQ Fs (HQL w)).ex = ((famPQ Fs (HQL w)).atoms, (qq w).head) := by
  rw [qq_head]; rfl

/-- **The kernel defines yes-instances**, second direction. -/
theorem isYes_of_KS (hw : 0 < w.length) (r₁ : R₁ w) (h : ∀ r₂ : R₂ w, ∃ r₃ : R₃ w, KS r₁ r₂ r₃) :
    IsYes (Spec.parse w) := by
  classical
  obtain ⟨off, ix, rc, hc, del', sl', src', arg', mqc, mcq, fp⟩ := r₁
  obtain ⟨r₃₀, hK₀⟩ := h (r₂₀ w)
  have hoff := off_eq off hK₀.1
  have hix := ix_eq ix hK₀.2.1
  subst hoff hix
  -- the facts of the first round
  obtain ⟨-, -, hwq1, hwq2, hwq3, hl1, hl2, hl3, hl4, hfp, -, hrcQ, hrcinj, hhc, -, hrep', hmqc,
    hmcq, -, -⟩ := hK₀
  have hwf : (Spec.parse w).WellFormed := (wf_iff hw).mpr ⟨hwq1, hwq2, hwq3⟩
  have hL : (Spec.parse w).InLanguage (qc w) := (lang_iff hw).mpr ⟨hl1, hl2, hl3, hl4⟩
  have hF : Fits (qc w) (Spec.parse w).pos (Spec.parse w).neg := by
    rw [fits_iff cFams (diag_OK _) (represents_HC hw) (qc w) qc_canonical]
    refine ⟨fun e he => ⟨_, hfp e he⟩, fun e he ⟨M, hM⟩ => ?_⟩
    obtain ⟨r₃, hK⟩ := h { r₂₀ w with fn := fun _ => M }
    exact hK.2.2.2.2.2.2.2.2.2.2.1 e he hM
  refine ⟨hwf, ?_⟩
  rw [show (Spec.parse w).candidate = qc w from parse_cand]
  -- the core `C`
  set C := (famPQ (CFams rc) (HQL w)).atoms with hC
  have hCcore : IsCoreOf C (Spec.parse w).query := by
    rw [parse_query]
    refine ⟨fun α hα => ?_, ?_, ?_, ?_⟩
    · obtain ⟨d, hd, rfl⟩ := (mem_C rc (HQL w) α).mp hα
      exact List.mem_toFinset.mpr ((mem_qq_body _).mpr ⟨d, hrcQ d hd, rfl⟩)
    · rw [← C_ex, isCoreEx_iff_KS (CFams rc) (diag_OK rc) HeadQ (HQL w) (represents_HQ hw)]
      intro M hM
      obtain ⟨r₃, hK⟩ := h { r₂₀ w with ec := M }
      exact hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM
    · rw [qq_canonical, ← C_ex]
      exact (homTo_iff_homS qAtFams (CFams rc) (diag_OK _) (diag_OK rc) (represents_HQ hw)
        (represents_HQ hw)).mpr ⟨_, hhc⟩
    · exact HomTo.of_subset fun α hα => by
        obtain ⟨d, hd, rfl⟩ := (mem_C rc (HQL w) α).mp hα
        exact List.mem_toFinset.mpr ((mem_qq_body (w := w) _).mpr ⟨d, hrcQ d hd, rfl⟩)
  rw [isRepair_iff hwf hL hF hCcore, parse_query]
  have hOK' := qFams_OK rc del' sl' src' arg' hrep'
  set Q'F := qFams rc del' sl' src' arg' with hQ'F
  set Q' := (famPQ Q'F (HQL w)).atoms with hQ'
  have hQ'core : IsCoreEx (Q', (qq w).head) := by
    rw [← Q_ex, isCoreEx_iff_KS Q'F hOK' HeadQ (HQL w) (represents_HQ hw)]
    intro M hM
    obtain ⟨r₃, hK⟩ := h { r₂₀ w with eq' := M }
    exact hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM
  have hQ'1 : HomTo (Q', (qq w).head) (qc w).canonical := by
    rw [← Q_ex, qc_canonical]
    exact (homTo_iff_homS Q'F cFams hOK' (diag_OK _) (represents_HQ hw) (represents_HC hw)).mpr ⟨_, hmqc⟩
  have hQ'2 : HomTo (qc w).canonical (Q', (qq w).head) := by
    rw [← Q_ex, qc_canonical]
    exact (homTo_iff_homS cFams Q'F (diag_OK _) hOK' (represents_HC hw) (represents_HQ hw)).mpr ⟨_, hmcq⟩
  refine ⟨Q', hQ'core, hQ'1, hQ'2, fun Q hlt hgood => ?_⟩
  -- represent the competitor
  have hsym : ∀ α ∈ Q \ C, ∃ a, SymOcc a ∧ relV w a = α.rel ∧ (args w a).length = α.args.length := by
    intro α hα
    have := hgood.1.2 α (by simpa [cqOf] using (Finset.mem_sdiff.mp hα).1)
    obtain ⟨a, ha, he⟩ := (symbolOccurs_iff' _).mp this
    simp only [Atom.symbol, Prod.mk.injEq] at he
    exact ⟨a, ha, he.1, he.2⟩
  have hcard : (Q \ C).card ≤ (Finset.univ.filter fun s : Pos w => IsD w 2 s).card := by
    have h1 : (Q \ C).card ≤ (sd C Q).card := Finset.card_le_card Finset.subset_union_right
    have h2 : (sd C Q').card ≤ C.card + Q'.card :=
      card_sd_le _ _ _ _ Finset.sdiff_subset Finset.sdiff_subset
    have h3 : C.card ≤ _ := card_C_le rc hrcQ
    have h4 := card_core_le Q' hQ'core hQ'1 hQ'2
    have h5 := card_atoms_le (w := w)
    omega
  have hinj : ∀ d d', rc d → rc d' → (atomT w d fun j => (j, j)) = (atomT w d' fun j => (j, j)) → d = d' :=
    fun d d' hd hd' he => by
      obtain ⟨h1, h2⟩ := (atomT_diag_eq_iff d d').mp he
      exact hrcinj d d' hd hd' h1 h2
  obtain ⟨π, hπ, del, sl, src, arg, hrep, hatoms, hcnt⟩ := represent hw rc hinj Q hsym hcard
  have hgood' : Good (Spec.parse w) (famPQ (qFams rc del sl src arg) (HQL w)).atoms := by
    rw [hatoms, good_perm π hπ]; exact hgood
  obtain ⟨hsafe, ⟨hfitP, hfitN⟩, hcore⟩ := (good_iff rc del sl src arg hw hwf hrcQ hrep).mp hgood'
  have hsd : (sd C (Q.image (Atom.rename π))).card = (sd C Q).card := by
    have := card_sd_image (perm_rename_injective π) C Q
    rwa [C_fixed rc π hπ] at this
  have hdec := decode_sd_le rc del' sl' src' arg' (HQL w)
  rw [← hC, ← hQ'F, ← hQ'] at hdec
  rw [← hC] at hcnt
  obtain ⟨I, hI⟩ := (injOK_iff (tagged del sl) (tagged del' sl')).mpr (by
    rw [card_tagged, card_tagged]
    omega)
  let hp : Pos w → Tm w → Tm w → Prop := fun e =>
    if he : PItem e then (hfitP e he).choose else fun _ _ => False
  obtain ⟨r₃, hK⟩ := h { r₂₀ w with del := del, sl := sl, src := src, arg := arg, inj := I, hp := hp }
  rcases hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hrep hI with hn | ⟨e, he, hne⟩ | ⟨e, he, hhe⟩ |
    ⟨hem, hns⟩
  · exact hn hsafe
  · apply hne
    show HomS (OffR w) (IxR w) (qFams rc del sl src arg) (eFams e) HeadQ (fun p => HeadOf p e) (hp e)
    simp only [hp, dif_pos he]
    exact (hfitP e he).choose_spec
  · exact hfitN e he ⟨_, hhe⟩
  · exact hns (hcore _ hem)

/-- The empty relations of the third round. -/
def r₃₀ (w : List Spec.Tok) : R₃ w := ⟨fun _ _ _ => False, fun _ _ => False⟩

/-- **The kernel defines yes-instances**, first direction. -/
theorem KS_of_isYes (hw : 0 < w.length) (hY : IsYes (Spec.parse w)) :
    ∃ r₁ : R₁ w, ∀ r₂ : R₂ w, ∃ r₃ : R₃ w, KS r₁ r₂ r₃ := by
  classical
  obtain ⟨hwf, hR⟩ := hY
  rw [parse_cand] at hR
  have hL := hR.1
  have hF := hR.2.1
  obtain ⟨C₀, hC₀⟩ := exists_core (Spec.parse w).query
  rw [parse_query] at hC₀
  -- positions for the atoms of `C₀`
  have hcd : ∀ α ∈ C₀, ∃ d, QAtom d ∧ (atomT w d fun j => (j, j)) = α := by
    intro α hα
    obtain ⟨d, hd, rfl⟩ := (mem_qq_body α).mp (List.mem_toFinset.mp (hC₀.1 hα))
    exact ⟨d, hd, rfl⟩
  let cd : Atom → Pos w := fun α => if h : α ∈ C₀ then (hcd α h).choose else ⟨0, hw⟩
  have hcdS : ∀ α ∈ C₀, QAtom (cd α) ∧ (atomT w (cd α) fun j => (j, j)) = α := fun α h => by
    simp only [cd, dif_pos h]; exact (hcd α h).choose_spec
  let rc : Pos w → Prop := fun d => ∃ α ∈ C₀, cd α = d
  have hrcQ : ∀ d, rc d → QAtom d := by rintro d ⟨α, hα, rfl⟩; exact (hcdS α hα).1
  have hinj : ∀ d d', rc d → rc d' → (atomT w d fun j => (j, j)) = (atomT w d' fun j => (j, j)) →
      d = d' := by
    rintro d d' ⟨α, hα, rfl⟩ ⟨α', hα', rfl⟩ he
    rw [(hcdS α hα).2, (hcdS α' hα').2] at he; rw [he]
  have hCdec : (famPQ (CFams rc) (HQL w)).atoms = C₀ := by
    ext α
    rw [mem_C]
    constructor
    · rintro ⟨d, ⟨β, hβ, rfl⟩, rfl⟩; rw [(hcdS β hβ).2]; exact hβ
    · intro hα; exact ⟨cd α, ⟨α, hα, rfl⟩, ((hcdS α hα).2).symm⟩
  -- the reformulation
  have hC₀' : IsCoreOf C₀ (Spec.parse w).query := by rw [parse_query]; exact hC₀
  obtain ⟨Q', hQ'core, hQ'1, hQ'2, hall⟩ := (isRepair_iff hwf hL hF hC₀').mp hR
  rw [parse_query] at hQ'core hQ'1 hQ'2
  -- represent `Q'`
  have hsym' : ∀ α ∈ Q' \ (famPQ (CFams rc) (HQL w)).atoms,
      ∃ a, SymOcc a ∧ relV w a = α.rel ∧ (args w a).length = α.args.length := by
    intro α hα
    obtain ⟨g, -, hg⟩ := hQ'1
    have := hg α (Finset.mem_sdiff.mp hα).1
    obtain ⟨d, hd, hde⟩ := (mem_qc_body _).mp (List.mem_toFinset.mp this)
    have hocc := hL.2 _ (List.mem_toFinset.mp this)
    obtain ⟨a, ha, he⟩ := (symbolOccurs_iff' _).mp hocc
    rw [hde, symbol_atomT] at he
    have hsymα : (α.rename g).symbol = α.symbol := Atom.symbol_rename g α
    rw [hde, symbol_atomT] at hsymα
    simp only [Atom.symbol, Prod.mk.injEq] at he hsymα
    exact ⟨a, ha, he.1.trans hsymα.1, he.2.trans hsymα.2⟩
  have hcard' : (Q' \ (famPQ (CFams rc) (HQL w)).atoms).card ≤
      (Finset.univ.filter fun s : Pos w => IsD w 2 s).card := by
    have h1 := Finset.card_le_card (Finset.sdiff_subset (s := Q') (t := (famPQ (CFams rc) (HQL w)).atoms))
    have h2 := card_core_le Q' hQ'core hQ'1 hQ'2
    have h3 := card_atoms_le (w := w)
    omega
  obtain ⟨π, hπ, del', sl', src', arg', hrep', hatoms', hcnt'⟩ := represent hw rc hinj Q' hsym' hcard'
  have hfix := head_fixed π hπ
  set Q'₁ := Q'.image (Atom.rename π) with hQ'₁
  have hcore₁ : IsCoreEx (Q'₁, (qq w).head) := (isCoreEx_perm_iff π Q' _ hfix).mpr hQ'core
  have hQ'₁1 : HomTo (Q'₁, (qq w).head) (qc w).canonical := (homTo_perm_left π Q' _ _ hfix).mpr hQ'1
  have hQ'₁2 : HomTo (qc w).canonical (Q'₁, (qq w).head) := (homTo_perm_right π _ Q' _ hfix).mpr hQ'2
  have hC₀fix : C₀.image (Atom.rename π) = C₀ := by rw [← hCdec]; exact C_fixed rc π hπ
  have hsd' : (sd C₀ Q'₁).card = (sd C₀ Q').card := by
    have := card_sd_image (perm_rename_injective π) C₀ Q'
    rwa [hC₀fix] at this
  rw [hCdec] at hcnt'
  have hOK' := qFams_OK rc del' sl' src' arg' hrep'
  -- the homomorphisms
  have hhcE : ∃ M, HomS (OffR w) (IxR w) qAtFams (CFams rc) HeadQ HeadQ M := by
    have := hC₀.2.2.1
    rw [qq_canonical, ← hCdec, ← C_ex] at this
    exact (homTo_iff_homS _ _ (diag_OK _) (diag_OK rc) (represents_HQ hw) (represents_HQ hw)).mp this
  have hmqcE : ∃ M, HomS (OffR w) (IxR w) (qFams rc del' sl' src' arg') cFams HeadQ HeadC M := by
    rw [← hatoms', ← Q_ex, qc_canonical] at hQ'₁1
    exact (homTo_iff_homS _ _ hOK' (diag_OK _) (represents_HQ hw) (represents_HC hw)).mp hQ'₁1
  have hmcqE : ∃ M, HomS (OffR w) (IxR w) cFams (qFams rc del' sl' src' arg') HeadC HeadQ M := by
    rw [← hatoms', ← Q_ex, qc_canonical] at hQ'₁2
    exact (homTo_iff_homS _ _ (diag_OK _) hOK' (represents_HC hw) (represents_HQ hw)).mp hQ'₁2
  obtain ⟨hfitP, hfitN⟩ := (fits_iff cFams (diag_OK _) (represents_HC hw) (qc w) qc_canonical).mp hF
  let fp : Pos w → Tm w → Tm w → Prop := fun e =>
    if he : PItem e then (hfitP e he).choose else fun _ _ => False
  let r₁ : R₁ w := ⟨OffR w, IxR w, rc, hhcE.choose, del', sl', src', arg', hmqcE.choose, hmcqE.choose, fp⟩
  refine ⟨r₁, fun r₂ => ?_⟩
  -- the conjuncts not involving the competitor
  have hbase : ∀ r₃ : R₃ w, (RepOK rc r₂.del r₂.sl r₂.src r₂.arg →
      InjOK (tagged r₂.del r₂.sl) (tagged del' sl') r₂.inj →
      ¬ Safe (OffR w) rc r₂.del r₂.sl r₂.src r₂.arg ∨
      (∃ e, PItem e ∧ ¬ HomS (OffR w) (IxR w) (qFams rc r₂.del r₂.sl r₂.src r₂.arg) (eFams e) HeadQ
        (fun p => HeadOf p e) (r₂.hp e)) ∨
      (∃ e, NItem e ∧ HomS (OffR w) (IxR w) (qFams rc r₂.del r₂.sl r₂.src r₂.arg) (eFams e) HeadQ
        (fun p => HeadOf p e) (r₃.hn e)) ∨
      (HomS (OffR w) (IxR w) (qFams rc r₂.del r₂.sl r₂.src r₂.arg)
        (qFams rc r₂.del r₂.sl r₂.src r₂.arg) HeadQ HeadQ r₃.em ∧
        ¬ Surj (OffR w) (qFams rc r₂.del r₂.sl r₂.src r₂.arg) r₃.em)) → KS r₁ r₂ r₃ := by
    intro r₃ hlast
    obtain ⟨hw1, hw2, hw3⟩ := (wf_iff hw).mp hwf
    obtain ⟨hl1, hl2, hl3, hl4⟩ := (lang_iff hw).mp hL
    refine ⟨off_step, ix_step, hw1, hw2, hw3, hl1, hl2, hl3, hl4, fun e he => ?_,
      fun e he hM => hfitN e he ⟨_, hM⟩, hrcQ, fun d d' hd hd' h1 h2 => hinj d d' hd hd'
        ((atomT_diag_eq_iff d d').mpr ⟨h1, h2⟩), hhcE.choose_spec, fun hM => ?_, hrep',
      hmqcE.choose_spec, hmcqE.choose_spec, fun hM => ?_, hlast⟩
    · show HomS (OffR w) (IxR w) cFams (eFams e) HeadC (fun p => HeadOf p e) (fp e)
      simp only [fp, dif_pos he]; exact (hfitP e he).choose_spec
    · have hcC : IsCoreEx (famPQ (CFams rc) (HQL w)).ex := by rw [C_ex, hCdec]; exact hC₀.2.1
      exact (isCoreEx_iff_KS (CFams rc) (diag_OK rc) HeadQ (HQL w) (represents_HQ hw)).mp hcC _ hM
    · have hcQ : IsCoreEx (famPQ (qFams rc del' sl' src' arg') (HQL w)).ex := by
        rw [Q_ex, hatoms']; exact hcore₁
      exact (isCoreEx_iff_KS _ hOK' HeadQ (HQL w) (represents_HQ hw)).mp hcQ _ hM
  by_cases hprem : RepOK rc r₂.del r₂.sl r₂.src r₂.arg ∧
      ∃ I, InjOK (tagged r₂.del r₂.sl) (tagged del' sl') I
  · obtain ⟨hrep, -⟩ := hprem
    set Q := (famPQ (qFams rc r₂.del r₂.sl r₂.src r₂.arg) (HQL w)).atoms with hQ
    by_cases hgood : Good (Spec.parse w) Q
    · -- `Q` is not smaller than `Q'`: the premise fails
      refine ⟨r₃₀ w, hbase _ fun _ hI => absurd hgood (hall Q ?_)⟩
      have h1 := decode_sd_le rc r₂.del r₂.sl r₂.src r₂.arg (HQL w)
      rw [hCdec, ← hQ] at h1
      have h2 := (injOK_iff (tagged r₂.del r₂.sl) (tagged del' sl')).mp ⟨_, hI⟩
      rw [card_tagged, card_tagged] at h2
      omega
    · rw [good_iff rc r₂.del r₂.sl r₂.src r₂.arg hw hwf hrcQ hrep] at hgood
      by_cases hs : Safe (OffR w) rc r₂.del r₂.sl r₂.src r₂.arg
      · by_cases hp : ∀ e, PItem e → ∃ M, HomS (OffR w) (IxR w) (qFams rc r₂.del r₂.sl r₂.src r₂.arg)
            (eFams e) HeadQ (fun p => HeadOf p e) M
        · by_cases hn : ∀ e, NItem e → ¬ ∃ M, HomS (OffR w) (IxR w)
              (qFams rc r₂.del r₂.sl r₂.src r₂.arg) (eFams e) HeadQ (fun p => HeadOf p e) M
          · have hc : ¬ ∀ M, HomS (OffR w) (IxR w) (qFams rc r₂.del r₂.sl r₂.src r₂.arg)
                (qFams rc r₂.del r₂.sl r₂.src r₂.arg) HeadQ HeadQ M →
                Surj (OffR w) (qFams rc r₂.del r₂.sl r₂.src r₂.arg) M := fun hc => hgood ⟨hs, ⟨hp, hn⟩, hc⟩
            push Not at hc
            obtain ⟨M, hM, hnM⟩ := hc
            exact ⟨⟨fun _ _ _ => False, M⟩, hbase _ fun _ _ => Or.inr (Or.inr (Or.inr ⟨hM, hnM⟩))⟩
          · push Not at hn
            obtain ⟨e, he, M, hM⟩ := hn
            exact ⟨⟨fun _ => M, fun _ _ => False⟩, hbase _ fun _ _ => Or.inr (Or.inr (Or.inl ⟨e, he, hM⟩))⟩
        · push Not at hp
          obtain ⟨e, he, hno⟩ := hp
          exact ⟨r₃₀ w, hbase _ fun _ _ => Or.inr (Or.inl ⟨e, he, hno _⟩)⟩
      · exact ⟨r₃₀ w, hbase _ fun _ _ => Or.inl hs⟩
  · exact ⟨r₃₀ w, hbase _ fun hrep hI => absurd ⟨hrep, _, hI⟩ hprem⟩

/-- **The semantic kernel defines the problem.** -/
theorem isYes_iff_KS (hw : 0 < w.length) :
    IsYes (Spec.parse w) ↔ ∃ r₁ : R₁ w, ∀ r₂ : R₂ w, ∃ r₃ : R₃ w, KS r₁ r₂ r₃ :=
  ⟨KS_of_isYes hw, fun ⟨r₁, h⟩ => isYes_of_KS hw r₁ h⟩

end MD

end PF
