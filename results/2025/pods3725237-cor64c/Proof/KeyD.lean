import Proof.KeyC

/-!
# `δ₁ ⊆ γ₂` gives a true `∀∃`-formula
-/

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

namespace PQ

open PF PF.Gadget

variable {A : Type} [(Language.qbf 2).Structure A] [LinearOrder A] [Finite A] [Nonempty A]

theorem tag_Lt (l : LK) (y : A) : tag (Lt l y) = .letter (.inl l) := tag_E (V_letter l y y y)

theorem co_Lt (l : LK) (y : A) (h : 0 < G.let_ar l) : co (Lt l y) 0 = y :=
  co_E (V_letter l y y y) 0 (by simpa [tar, lar] using h)

theorem tag_At {k : AK} {a b d : A} (h : V (.atom (.inl k)) a b d) :
    tag (At k a b d) = .atom (.inl k) := tag_E h

/-- A `δ₁` atom with a given letter. -/
theorem d1_letter {T' : G.M A} {l : LK} {y : A} (hd : IsD1A T') (hl : LetE T' (Lt l y)) :
    ∃ k σ, tag T' = .atom (.inl k) ∧ G.d1 (G.src k).1 = true ∧ (l, σ) ∈ G.letsK k ∧
      (0 < G.let_ar l → y = co T' (σ 0)) := by
  obtain ⟨a, ha, hd1⟩ := hd
  rcases a with k | v
  · obtain ⟨l', σ, hm, ht, hc⟩ := (letE_iff ha).mp hl
    rw [tag_Lt] at ht
    simp only [Tag.letter.injEq, Sum.inl.injEq] at ht
    subst ht
    exact ⟨k, σ, ha, hd1, hm, fun h => by rw [← hc 0 h, co_Lt _ _ h]⟩
  · have := letE_marker ha hl
    rw [tag_Lt] at this
    simp at this

theorem V_var_s {m : Mode} {c x d : A} (h : V (.atom (.inl (.sel m))) c x d) :
    V (.var (.s m) : Tag VK AK LK) c x x := by
  simp_V_at h; simp_V; cases m <;> simpa using h

theorem Ss_inj {m m' : Mode} {a b c x : A} (h₁ : V (.var (.s m) : Tag VK AK LK) a b b)
    (h₂ : V (.var (.s m') : Tag VK AK LK) c x x) (h : Ss m a b = Ss m' c x) :
    m = m' ∧ a = c ∧ b = x := by
  obtain ⟨ht, hc⟩ := E_inj h₁ h₂ h
  simp only [Tag.var.injEq, VK.s.injEq] at ht
  exact ⟨ht, by simpa using hc 0 (by simp [tar, G]), by simpa using hc 1 (by simp [tar, G])⟩

theorem Gg_inj {a x : A} (h₁ : V (.var .g : Tag VK AK LK) a a a)
    (h₂ : V (.var .g : Tag VK AK LK) x x x) (h : Gg a = Gg x) : a = x := by
  obtain ⟨-, hc⟩ := E_inj h₁ h₂ h
  simpa using hc 0 (by simp [tar, G])

theorem Gg_ne_N0 {x : A} (h : V (.var .g : Tag VK AK LK) x x x) : Gg x ≠ Nn0 A := by
  intro he
  have := (E_inj h V_N0 he).1
  simp at this

theorem Lt_t_ne_f (a b : A) : Lt .t a ≠ Lt .f b := fun h => by
  have := Lt_ne h; simp at this

theorem Lt_f_ne_t (a b : A) : Lt .f a ≠ Lt .t b := fun h => by
  have := Lt_ne h; simp at this

/-- The atoms of a source selector. -/
theorem src_Ss {T : G.M A} {m : Mode} {c x : A} (hV : V (.var (.s m) : Tag VK AK LK) c x x)
    {k : AK} (hk : tag T = .atom (.inl k)) (hs : srcOf T = Ss m c x) :
    (G.src k).1 = .s m ∧ co T ((G.src k).2 0) = c ∧ co T ((G.src k).2 1) = x := by
  have h1 := tag_srcOf hk
  rw [hs, Ss, tag_E hV] at h1
  simp only [Tag.var.injEq] at h1
  refine ⟨h1.symm, ?_, ?_⟩
  · have := co_srcOf hk 0 (by rw [← h1]; simp [G])
    rw [hs, Ss, co_E hV 0 (by simp [tar, G])] at this
    simpa using this.symm
  · have := co_srcOf hk 1 (by rw [← h1]; simp [G])
    rw [hs, Ss, co_E hV 1 (by simp [tar, G])] at this
    simpa using this.symm

theorem toQBF (hc : ContainedE G A) : QBFPi 2 A := by
  classical
  rw [qbfPi2_iff]
  intro ν₀
  let χ : G.M A → G.M A := fun T =>
    if tag T = .atom (.inl .choice) ∧ ¬ν₀ (co T 0) then labOf (occOf T true)
    else labOf (occOf T false)
  have hχ : ∀ T, IsD1A T → LetE T (χ T) := by
    intro T ⟨a, ha, _⟩
    by_cases h : tag T = .atom (.inl .choice) ∧ ¬ν₀ (co T 0)
    · refine ⟨a, true, ha, ?_, by simp only [χ, if_pos h]⟩
      rw [ha] at h; cases h.1; rfl
    · exact ⟨a, false, ha, aLet_false a, by simp only [χ, if_neg h]⟩
  -- the choice on choice atoms
  have chiC : ∀ {x b d : A}, V (.atom (.inl .choice) : Tag VK AK LK) x b d →
      χ (At .choice x b d) = if ν₀ x then Lt .t x else Lt .f x := by
    intro x b d hV
    have hT := tag_At hV
    have h0 : co (At .choice x b d) 0 = x := co_E hV 0 (by simp [tar, aar, G])
    have hlab : ∀ (bb : Bool) (l : LK), G.aLet (.inl .choice) bb = some (.inl l, id) →
        labOf (occOf (At .choice x b d) bb) = Lt l x := by
      intro bb l hl
      obtain ⟨h1, -⟩ := labOf_occ good.toOk hT hl
      have hl0 : G.let_ar l = 0 := by
        cases bb <;> simp [aLet, G] at hl <;> subst hl <;> rfl
      exact ext_lt (h1.trans (tag_Lt l x).symm) (fun i hi => by
        rw [h1] at hi; simp [tar, lar, hl0] at hi)
    by_cases hν : ν₀ x
    · have hn : ¬(tag (At .choice x b d) = .atom (.inl .choice) ∧ ¬ν₀ (co (At .choice x b d) 0)) :=
        fun h => h.2 (by rw [h0]; exact hν)
      simp only [χ, if_neg hn, if_pos hν]
      exact hlab false .t rfl
    · have hn : tag (At .choice x b d) = .atom (.inl .choice) ∧ ¬ν₀ (co (At .choice x b d) 0) :=
        ⟨hT, by rw [h0]; exact hν⟩
      simp only [χ, if_pos hn, if_neg hν]
      exact hlab true .f rfl
  have chi1 : ∀ {T' S U L : G.M A}, IsD1A T' → Facts T' S U (· = L) → χ T' = L :=
    fun hd hf => (hf.2.2 _).mp (hχ _ hd)
  obtain ⟨H, hH⟩ := hc χ hχ
  refine ⟨fun x => H (Yy x) = Nn1 A, fun c hcl => ?_⟩
  -- a `γ₂` atom gives a `δ₁` atom
  have use : ∀ {T S U L : G.M A}, IsAtom T → ¬IsD1A T → Facts T S U (· = L) →
      ∃ T', IsD1A T' ∧ srcOf T' = H S ∧ tgtOf T' = H U ∧ LetE T' L ∧ χ T' = L := by
    intro T S U L hT hnd hf
    obtain ⟨T', hd, hs, ht, hl⟩ := hH T hT hnd
    refine ⟨T', hd, hf.1 ▸ hs, hf.2.1 ▸ ht, ?_, (hf.2.2 _).mp hl⟩
    have := (hf.2.2 _).mp hl
    rw [← this]; exact hχ T' hd
  have notd1 : ∀ {k : AK} {a b d : A}, V (.atom (.inl k)) a b d → G.d1 (G.src k).1 = false →
      IsAtom (At k a b d) ∧ ¬IsD1A (At k a b d) := by
    intro k a b d hV hk
    refine ⟨⟨_, tag_At hV⟩, fun ⟨a', ha', hd⟩ => ?_⟩
    rw [tag_At hV] at ha'
    cases ha'
    simp [isD1, hk] at hd
  -- the selector of the clause
  have hV1 : V (.atom (.inl .csel) : Tag VK AK LK) c c c := by simp_V; exact hcl
  obtain ⟨T₁, hd₁, hs₁, -, hl₁, -⟩ := use (notd1 hV1 rfl).1 (notd1 hV1 rfl).2 (facts_csel hV1)
  obtain ⟨k, σ, hk, hk1, hm, hy⟩ := d1_letter hd₁ hl₁
  cases k <;> simp [letsK, G] at hm hk1
  rename_i m
  subst hm
  have hy' : c = co T₁ 0 := hy (by simp [G])
  obtain ⟨hT₁e, hV₁⟩ := at_self hk
  rw [← hy'] at hV₁ hT₁e
  generalize hx : co T₁ 1 = x at hV₁ hT₁e
  have hsrc : H (Cc c) = Ss m c x := by
    rw [← hs₁, hT₁e, (facts_sel hV₁).1]
  have hVs : V (.var (.s m) : Tag VK AK LK) c x x := V_var_s hV₁
  have hsel := hV₁
  simp_V_at hsel
  -- the γ₂ atoms around the clause, and their images
  have cev_img : QCl c ∧ (QPos c x ∨ QNeg c x) ∧ QBlk 1 x →
      (H (Yy x) = Nn1 A ∧ m ≠ .ng) ∨ (H (Yy x) = Nn0 A ∧ m ≠ .pe) := by
    intro hc2
    have hV2 : V (.atom (.inl .cev) : Tag VK AK LK) c x x := by simp_V; exact hc2
    obtain ⟨T₂, hd₂, hs₂, ht₂, hl₂, -⟩ := use (notd1 hV2 rfl).1 (notd1 hV2 rfl).2 (facts_cev hV2)
    rw [hsrc] at hs₂
    obtain ⟨k₂, σ₂, hk₂, hk₂1, hm₂, hy₂⟩ := d1_letter hd₂ hl₂
    obtain ⟨hsk, hs0, hs1⟩ := src_Ss hVs hk₂ hs₂
    have hy₂' := hy₂ (by simp [G])
    obtain ⟨hT₂e, hV₂⟩ := at_self hk₂
    cases k₂ <;> simp [letsK, G] at hm₂ hk₂1 hsk <;> subst hm₂ <;> subst hsk
    · -- ev1
      left
      refine ⟨by rw [← ht₂, hT₂e, (facts_ev1 hV₂).2.1], fun hng => ?_⟩
      subst hng
      simp_V_at hV₂
      simp only [id, k2] at hs0 hs1 hy₂'
      exact absurd (hs1.trans hy₂') (by clear * - hV₂; tauto)
    · -- ev0
      right
      refine ⟨by rw [← ht₂, hT₂e, (facts_ev0 hV₂).2.1], fun hpe => ?_⟩
      subst hpe
      simp_V_at hV₂
      simp only [id, k2] at hs0 hs1 hy₂'
      exact absurd (hs1.trans hy₂') (by clear * - hV₂; tauto)
  have rp_img : QCl c ∧ QPos c x ∧ QBlk 0 x → m = .pu → H (Rp c x) = Gg x := by
    intro hc2 hpu
    subst hpu
    have hV2 : V (.atom (.inl .clp) : Tag VK AK LK) c x x := by simp_V; exact hc2
    obtain ⟨T₂, hd₂, hs₂, ht₂, hl₂, -⟩ := use (notd1 hV2 rfl).1 (notd1 hV2 rfl).2 (facts_clp hV2)
    rw [hsrc] at hs₂
    obtain ⟨k₂, σ₂, hk₂, hk₂1, hm₂, hy₂⟩ := d1_letter hd₂ hl₂
    obtain ⟨hsk, hs0, hs1⟩ := src_Ss hVs hk₂ hs₂
    have hy₂' := hy₂ (by simp [G])
    obtain ⟨hT₂e, hV₂⟩ := at_self hk₂
    cases k₂ <;> simp [letsK, G] at hm₂ hk₂1 hsk <;> subst hm₂
    · -- lp
      subst hsk
      simp_V_at hV₂
      simp only [id, k2] at hs0 hs1 hy₂'
      exact absurd (hs1.trans hy₂') (by clear * - hV₂; tauto)
    · -- lpg
      rw [← ht₂, hT₂e, (facts_lpg hV₂).2.1]
      simp only [G, id] at hs1
      rw [hs1]
  have rn_img : QCl c ∧ QNeg c x ∧ QBlk 0 x → m = .ng → H (Rn c x) = Gg x := by
    intro hc2 hng
    subst hng
    have hV2 : V (.atom (.inl .cln) : Tag VK AK LK) c x x := by simp_V; exact hc2
    obtain ⟨T₂, hd₂, hs₂, ht₂, hl₂, -⟩ := use (notd1 hV2 rfl).1 (notd1 hV2 rfl).2 (facts_cln hV2)
    rw [hsrc] at hs₂
    obtain ⟨k₂, σ₂, hk₂, hk₂1, hm₂, hy₂⟩ := d1_letter hd₂ hl₂
    obtain ⟨hsk, hs0, hs1⟩ := src_Ss hVs hk₂ hs₂
    have hy₂' := hy₂ (by simp [G])
    obtain ⟨hT₂e, hV₂⟩ := at_self hk₂
    cases k₂ <;> simp [letsK, G] at hm₂ hk₂1 hsk <;> subst hm₂
    · -- ln
      subst hsk
      simp_V_at hV₂
      simp only [id, k2] at hs0 hs1 hy₂'
      exact absurd (hs1.trans hy₂') (by clear * - hV₂; tauto)
    · -- lng
      rw [← ht₂, hT₂e, (facts_lng hV₂).2.1]
      simp only [G, id] at hs1
      rw [hs1]
  have hVg : QBlk 0 x → V (.var .g : Tag VK AK LK) x x x := fun h => V_Gg.mpr h
  have t_read : QCl c ∧ QPos c x ∧ QBlk 0 x → H (Rp c x) = Gg x → ν₀ x := by
    intro hc3 hR
    have hV3 : V (.atom (.inl .rpt) : Tag VK AK LK) c x x := by simp_V; exact hc3
    obtain ⟨T₃, hd₃, hs₃, -, hl₃, hχ₃⟩ := use (notd1 hV3 rfl).1 (notd1 hV3 rfl).2 (facts_rpt hV3)
    rw [hR] at hs₃
    obtain ⟨k₃, σ₃, hk₃, hk₃1, hm₃, -⟩ := d1_letter hd₃ hl₃
    obtain ⟨hT₃e, hV₃⟩ := at_self hk₃
    cases k₃ <;> simp [letsK, G] at hm₃ hk₃1
    · -- choice
      have hsrc3 := (facts_choice hV₃).1
      rw [← hT₃e, hs₃] at hsrc3
      have hVg' : V (.var .g : Tag VK AK LK) (co T₃ 0) (co T₃ 0) (co T₃ 0) :=
        V_Gg.mpr (by simp_V_at hV₃; exact hV₃)
      have hx3 := Gg_inj (hVg hc3.2.2) hVg' hsrc3
      rw [hT₃e, chiC hV₃, ← hx3] at hχ₃
      by_contra hν
      rw [if_neg hν] at hχ₃
      exact Lt_f_ne_t _ _ hχ₃
    · -- n0t
      have hsrc3 := (facts_n0t hV₃).1
      rw [← hT₃e, hs₃] at hsrc3
      exact absurd hsrc3 (Gg_ne_N0 (hVg hc3.2.2))
  have f_read : QCl c ∧ QNeg c x ∧ QBlk 0 x → H (Rn c x) = Gg x → ¬ν₀ x := by
    intro hc3 hR hν
    have hV3 : V (.atom (.inl .rnf) : Tag VK AK LK) c x x := by simp_V; exact hc3
    obtain ⟨T₃, hd₃, hs₃, -, hl₃, hχ₃⟩ := use (notd1 hV3 rfl).1 (notd1 hV3 rfl).2 (facts_rnf hV3)
    rw [hR] at hs₃
    obtain ⟨k₃, σ₃, hk₃, hk₃1, hm₃, -⟩ := d1_letter hd₃ hl₃
    obtain ⟨hT₃e, hV₃⟩ := at_self hk₃
    cases k₃ <;> simp [letsK, G] at hm₃ hk₃1
    · -- choice
      have hsrc3 := (facts_choice hV₃).1
      rw [← hT₃e, hs₃] at hsrc3
      have hVg' : V (.var .g : Tag VK AK LK) (co T₃ 0) (co T₃ 0) (co T₃ 0) :=
        V_Gg.mpr (by simp_V_at hV₃; exact hV₃)
      have hx3 := Gg_inj (hVg hc3.2.2) hVg' hsrc3
      rw [hT₃e, chiC hV₃, ← hx3, if_pos hν] at hχ₃
      exact Lt_t_ne_f _ _ hχ₃
    · -- n0f
      have hsrc3 := (facts_n0f hV₃).1
      rw [← hT₃e, hs₃] at hsrc3
      exact absurd hsrc3 (Gg_ne_N0 (hVg hc3.2.2))
  cases m
  · -- pu
    have h : QCl c ∧ QPos c x ∧ QBlk 0 x := by simpa using hsel
    exact ⟨x, Or.inl ⟨h.2.1, Or.inl ⟨h.2.2, t_read h (rp_img h rfl)⟩⟩⟩
  · -- pe
    have h : QCl c ∧ QPos c x ∧ QBlk 1 x := by simpa using hsel
    rcases cev_img ⟨h.1, Or.inl h.2.1, h.2.2⟩ with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact ⟨x, Or.inl ⟨h.2.1, Or.inr ⟨h.2.2, h1⟩⟩⟩
    · exact absurd rfl h2
  · -- ng
    have h : QCl c ∧ QNeg c x := by simpa using hsel
    refine ⟨x, Or.inr ⟨h.2, ?_⟩⟩
    rintro (⟨hb, hν⟩ | ⟨hb, hν⟩)
    · exact f_read ⟨h.1, h.2, hb⟩ (rn_img ⟨h.1, h.2, hb⟩ rfl) hν
    · rcases cev_img ⟨h.1, Or.inr h.2, hb⟩ with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact absurd rfl h2
      · exact N0_ne_N1 (h1.symm.trans hν)

end PQ
