import Proof.HardTree

/-!
# The reduction from 3-colorability: correctness and NP-hardness
-/

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

namespace PF.Hard

theorem chK_sL : ∀ k t, chK (.sL k) t = 0 := by decide

section Main

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

omit [Language.graph.Structure A] in
theorem exists_sorted (P : A × A → Prop) [Finite A] :
    ∃ E : List (A × A), E.Pairwise (fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) ∧
      ∀ p, p ∈ E ↔ P p := by
  classical
  have := Fintype.ofFinite A
  let F : Finset (A ×ₗ A) := Finset.univ.filter fun p => P (ofLex p)
  refine ⟨(F.sort).map ofLex, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (F.sortedLT_sort).pairwise.imp ?_
    intro a b h
    exact Prod.Lex.lt_iff.mp h
  · intro p
    simp [F, Finset.mem_sort]

theorem holds_O [Finite A] {S : FinPresentation L} (hw : WF S) (e : O A ≃[L] Fin S.card)
    (m : A) (hm : ∀ a, m ≤ a) : Spec.Holds (O A) ↔ ThreeColorable A := by
  obtain ⟨E, hEs, hEm⟩ := exists_sorted (fun p : A × A => Adj p.1 p.2)
  -- the numbers
  let vn : A → ℕ := fun a => oh e (gV a)
  let zn₁ : A × A → ℕ := fun p => oh e (gE m hm .pZ1 p)
  let zn₂ : A × A → ℕ := fun p => oh e (gE m hm .pZ2 p)
  let cn : Fin 3 → ℕ := fun j => oh e (eR m hm (.pC j) rfl)
  have hgE : ∀ t, domT t = 1 → ∀ p ∈ E, (gE m hm t p).1 = (t, vp p) :=
    fun t ht p hp => gE_val m hm t ht p ((hEm p).mp hp)
  have hgE_t : ∀ t, domT t = 1 → ∀ p ∈ E, (gE m hm t p).1.1 = t :=
    fun t ht p hp => by rw [hgE t ht p hp]
  have hgE_w : ∀ t, domT t = 1 → ∀ p ∈ E, (gE m hm t p).1.2 = vp p :=
    fun t ht p hp => by rw [hgE t ht p hp]
  -- the elements whose tag has domain `1` are at edges
  have hedge : ∀ y : O A, domT y.1.1 = 1 → (y.1.2 0, y.1.2 1) ∈ E ∧
      y = gE m hm y.1.1 (y.1.2 0, y.1.2 1) := by
    intro y hy
    have hd := mem_O y
    unfold DomP at hd
    simp only [hy, if_neg (by decide : ¬ (1 = 0)), if_true] at hd
    have hp : (y.1.2 0, y.1.2 1) ∈ E := (hEm _).mpr hd
    refine ⟨hp, O_ext.mpr ⟨(hgE_t _ hy _ hp).symm, ?_⟩⟩
    rw [hgE_w _ hy _ hp]
    exact fin2_ext.mpr ⟨rfl, rfl⟩
  -- numbers of the nodes
  have hz : ∀ x : O A, (∀ t, bitK x.1.1 t = 0) → numOf S (e x) = z₀ S :=
    fun x hx => num_z e x fun p => bitP_none _ _ hx _ _
  have hvn₁ : ∀ p ∈ E, numOf S (e (gE m hm .bX1 p)) = vn p.1 := by
    intro p hp
    apply num_oh
    intro y hy
    rw [hgE_t _ rfl p hp, hgE_w _ rfl p hp, bitP_bX1]
    constructor
    · rintro ⟨h1, h2⟩
      have hd := mem_O y
      unfold DomP at hd; rw [h1] at hd; simp [domT] at hd
      refine O_ext.mpr ⟨h1, fin2_ext.mpr ⟨h2.symm, ?_⟩⟩
      simp [gV, ← hd, ← h2]
    · rintro rfl; simp [gV]
  have hvn₂ : ∀ p ∈ E, numOf S (e (gE m hm .bX2 p)) = vn p.2 := by
    intro p hp
    apply num_oh
    intro y hy
    rw [hgE_t _ rfl p hp, hgE_w _ rfl p hp, bitP_bX2]
    constructor
    · rintro ⟨h1, h2⟩
      have hd := mem_O y
      unfold DomP at hd; rw [h1] at hd; simp [domT] at hd
      refine O_ext.mpr ⟨h1, fin2_ext.mpr ⟨h2.symm, ?_⟩⟩
      simp [gV, ← hd, ← h2]
    · rintro rfl; simp [gV]
  have hzn₁ : ∀ p ∈ E, numOf S (e (gE m hm .bZ1 p)) = zn₁ p := by
    intro p hp
    apply num_oh
    intro y hy
    rw [hgE_t _ rfl p hp, hgE_w _ rfl p hp, bitP_bZ1]
    constructor
    · rintro ⟨h1, h2⟩
      exact O_ext.mpr ⟨by rw [h1, hgE_t _ rfl p hp], by rw [← h2, hgE_w _ rfl p hp]⟩
    · rintro rfl; exact ⟨hgE_t _ rfl p hp, (hgE_w _ rfl p hp).symm⟩
  have hzn₂ : ∀ p ∈ E, numOf S (e (gE m hm .bZ2 p)) = zn₂ p := by
    intro p hp
    apply num_oh
    intro y hy
    rw [hgE_t _ rfl p hp, hgE_w _ rfl p hp, bitP_bZ2]
    constructor
    · rintro ⟨h1, h2⟩
      exact O_ext.mpr ⟨by rw [h1, hgE_t _ rfl p hp], by rw [← h2, hgE_w _ rfl p hp]⟩
    · rintro rfl; exact ⟨hgE_t _ rfl p hp, (hgE_w _ rfl p hp).symm⟩
  have hcn : ∀ p ∈ E, ∀ k, numOf S (e (gE m hm (.sL k) p)) = cn (col k) := by
    intro p hp k
    apply num_oh
    intro y hy
    rw [hgE_t _ rfl p hp, hgE_w _ rfl p hp, bitP_sL]
    constructor
    · intro h1
      exact O_ext.mpr ⟨h1, eq_mm m hm y.1.1 (by rw [h1]; rfl) y.1.2 (mem_O y)⟩
    · rintro rfl; rfl
  -- the trees
  let lab := plabOf S
  have hT_B : tau S lab (e (eR m hm .bR rfl)) = (inst E vn zn₁ zn₂ cn (z₀ S)).body := by
    rw [tau_kids hw e lab _ (E.map (gE m hm .bG))]
    · simp only [inst, List.map_map]
      rw [show lab (e (eR m hm .bR rfl)) = .sym (z₀ S) by
        simp only [lab]; rw [plab_sym e _ rfl, hz _ (by show ∀ t, bitK .bR t = 0; decide)] ]
      congr 1
      apply List.map_congr_left
      intro p hp
      simp only [Function.comp_apply]
      have h1 := hgE_t .bZ1 rfl p hp
      have h2 := hgE_t .bX1 rfl p hp
      have h3 := hgE_t .bX2 rfl p hp
      have h4 := hgE_t .bZ2 rfl p hp
      have h0 := hgE_t .bG rfl p hp
      rw [tau_kids hw e lab _ [gE m hm .bZ1 p, gE m hm .bX1 p, gE m hm .bX2 p, gE m hm .bZ2 p] ]
      · simp only [List.map_cons, List.map_nil, gadB]
        rw [tau_leaf hw e lab (gE m hm .bZ1 p) (by rw [h1]; decide),
          tau_leaf hw e lab (gE m hm .bX1 p) (by rw [h2]; decide),
          tau_leaf hw e lab (gE m hm .bX2 p) (by rw [h3]; decide),
          tau_leaf hw e lab (gE m hm .bZ2 p) (by rw [h4]; decide)]
        simp only [lab]
        rw [plab_sym e _ (by rw [h0]; rfl), hz _ (by rw [h0]; decide),
          plab_ivar e _ (by rw [h1]; rfl), hzn₁ p hp,
          plab_nvar e _ (by rw [h2]; rfl), hvn₁ p hp,
          plab_nvar e _ (by rw [h3]; rfl), hvn₂ p hp,
          plab_ivar e _ (by rw [h4]; rfl), hzn₂ p hp]
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, lt_O, h1, h2, h3, h4]
        simp [idx]
      · intro y
        rw [child_O, h0, hgE_w .bG rfl p hp, chP_bG]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨Or.inl h1, (hgE_w .bZ1 rfl p hp).symm⟩
          · exact ⟨Or.inr (Or.inl h2), (hgE_w .bX1 rfl p hp).symm⟩
          · exact ⟨Or.inr (Or.inr (Or.inl h3)), (hgE_w .bX2 rfl p hp).symm⟩
          · exact ⟨Or.inr (Or.inr (Or.inr h4)), (hgE_w .bZ2 rfl p hp).symm⟩
        · rintro ⟨ht, hw'⟩
          have hy1 : domT y.1.1 = 1 := by rcases ht with h | h | h | h <;> rw [h] <;> rfl
          have hy := (hedge y hy1).2
          have hpq : (y.1.2 0, y.1.2 1) = p := by
            rw [← hw']; rfl
          rw [hpq] at hy
          rcases ht with h | h | h | h <;> rw [h] at hy <;> simp [hy]
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ hEs
      intro p q hp hq h
      rw [lt_O, hgE_t .bG rfl p hp, hgE_t .bG rfl q hq, hgE_w .bG rfl p hp, hgE_w .bG rfl q hq]
      exact Or.inr ⟨rfl, h⟩
    · intro y
      rw [child_O]
      simp only [eR, mk_t, mk_w, chP_bR, List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact hgE_t .bG rfl p hp
      · intro h
        have := hedge y (by rw [h]; rfl)
        have h' := this.2
        rw [h] at h'
        exact ⟨_, this.1, h'.symm⟩
  have hT_H : tau S lab (e (eR m hm .hR rfl)) = (inst E vn zn₁ zn₂ cn (z₀ S)).head := by
    rw [tau_leaf hw e lab _ (by show ∀ t, chK .hR t = 0; decide)]
    simp only [inst, lab]
    rw [plab_sym e _ rfl, hz _ (by show ∀ t, bitK .hR t = 0; decide)]
  have hT_T : tau S (numOf S) (e (eR m hm .tR rfl)) = (inst E vn zn₁ zn₂ cn (z₀ S)).target := by
    rw [tau_leaf hw e _ _ (by show ∀ t, chK .tR t = 0; decide)]
    simp only [inst]
    rw [hz _ (by show ∀ t, bitK .tR t = 0; decide)]
  have hT_S : tau S (numOf S) (e (eR m hm .sR rfl)) = (inst E vn zn₁ zn₂ cn (z₀ S)).source := by
    rw [tau_kids hw e _ _ (E.map (gE m hm .sE))]
    · simp only [inst, List.map_map]
      rw [hz _ (by show ∀ t, bitK .sR t = 0; decide)]
      congr 1
      apply List.map_congr_left
      intro p hp
      simp only [Function.comp_apply]
      rw [tau_kids hw e _ _ ((List.finRange 7).map fun k => gE m hm (.sL k) p)]
      · rw [hz _ (by rw [hgE_t .sE rfl p hp]; decide), gadS, leavesS, List.map_map]
        congr 1
        apply List.map_congr_left
        intro k _
        simp only [Function.comp_apply]
        rw [tau_leaf hw e _ _ (by rw [hgE_t (.sL k) rfl p hp]; exact chK_sL k), hcn p hp k]
      · rw [List.pairwise_map]
        refine (List.sortedLT_finRange 7).pairwise.imp ?_
        intro a b h
        rw [lt_O, hgE_t (.sL a) rfl p hp, hgE_t (.sL b) rfl p hp]
        exact Or.inl (by simp [idx]; exact h)
      · intro y
        rw [child_O, hgE_t .sE rfl p hp, hgE_w .sE rfl p hp, chP_sE]
        simp only [List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro ⟨k, rfl⟩; exact ⟨⟨k, hgE_t (.sL k) rfl p hp⟩, (hgE_w (.sL k) rfl p hp).symm⟩
        · rintro ⟨⟨k, hk⟩, hw'⟩
          have hy := (hedge y (by rw [hk]; rfl)).2
          have hpq : (y.1.2 0, y.1.2 1) = p := by
            rw [← hw']; rfl
          rw [hpq, hk] at hy
          exact ⟨k, hy.symm⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ hEs
      intro p q hp hq h
      rw [lt_O, hgE_t .sE rfl p hp, hgE_t .sE rfl q hq, hgE_w .sE rfl p hp, hgE_w .sE rfl q hq]
      exact Or.inr ⟨rfl, h⟩
    · intro y
      rw [child_O]
      simp only [eR, mk_t, mk_w, chP_sR, List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact hgE_t .sE rfl p hp
      · intro h
        have := hedge y (by rw [h]; rfl)
        have h' := this.2
        rw [h] at h'
        exact ⟨_, this.1, h'.symm⟩
  -- the roots
  obtain ⟨rB, rH, rS, rT, hB, hH, hS, hT, hdec⟩ := decodeStd_eq hw
  have hsrt : ∀ x : O A, srtOf S (e x) = srtT x.1.1 := by
    intro x
    have hb := (hw.body_iff (e x)).symm.trans ((rel1 e tpBody x).trans (body_O x))
    have hh := (hw.head_iff (e x)).symm.trans ((rel1 e tpHead x).trans (head_O x))
    have hs := (hw.src_iff (e x)).symm.trans ((rel1 e tpSrc x).trans (src_O x))
    have ht := (hw.tgt_iff (e x)).symm.trans ((rel1 e tpTgt x).trans (tgt_O x))
    have hp := (hw.pos_iff (e x)).symm.trans ((rel1 e tpPos x).trans (pos_O x))
    cases h : srtT x.1.1
    · exact hb.mpr h
    · exact hh.mpr h
    · exact hs.mpr h
    · exact ht.mpr h
    · exact hp.mpr h
  have hroot : ∀ (s : Srt) (hs : s ≠ .pos) (r : Fin S.card), IsRootOf S s r →
      r = e (eR m hm (rootT s) (rootT_spec s hs).2.1) := by
    intro s hs r hr
    refine (hr.2.2 _ ?_ ?_).symm
    · rw [hsrt]; exact (rootT_spec s hs).1
    · intro y hy
      have h2 := (rel2 e tpChild (e.symm y) (eR m hm (rootT s) (rootT_spec s hs).2.1)).mp
        (by simpa using hy)
      rw [child_O] at h2
      exact chP_ne h2 ((rootT_spec s hs).2.2 _)
  rw [hroot .body (by simp) rB hB] at hdec
  rw [hroot .head (by simp) rH hH] at hdec
  rw [hroot .src (by simp) rS hS] at hdec
  rw [hroot .tgt (by simp) rT hT] at hdec
  rw [holds_iff S hw.std e, hdec]
  change IsYes ⟨tau S lab (e (eR m hm .bR rfl)), tau S lab (e (eR m hm .hR rfl)),
    tau S (numOf S) (e (eR m hm .sR rfl)), tau S (numOf S) (e (eR m hm .tR rfl))⟩ ↔ _
  rw [hT_B, hT_H, hT_S, hT_T]
  rw [comb]
  · constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, fun x y hxy => hc (x, y) ((hEm _).mpr hxy)⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, fun p hp => hc p.1 p.2 ((hEm p).mp hp)⟩
  · intro a b h
    have := oh_inj e _ _ (by simp [gV, srtT]) h
    have := congrArg (fun y : O A => y.1.2 0) this
    simpa [gV] using this
  · intro j j' h
    have := oh_inj e _ _ (by simp [eR, srtT]) h
    have := congrArg (fun y : O A => y.1.1) this
    simpa [eR] using this
  · intro p hp q hq h
    have := oh_inj e _ _ (by rw [hgE_t .pZ1 rfl p hp]; rfl) h
    have := congrArg (fun y : O A => y.1.2) this
    simp only [hgE_w .pZ1 rfl p hp, hgE_w .pZ1 rfl q hq] at this
    exact Prod.ext (congrFun this 0) (congrFun this 1)
  · intro p hp q hq h
    have := oh_inj e _ _ (by rw [hgE_t .pZ2 rfl p hp]; rfl) h
    have := congrArg (fun y : O A => y.1.2) this
    simp only [hgE_w .pZ2 rfl p hp, hgE_w .pZ2 rfl q hq] at this
    exact Prod.ext (congrFun this 0) (congrFun this 1)
  · intro p hp q hq h
    have := oh_inj e _ _ (by rw [hgE_t .pZ1 rfl p hp]; rfl) h
    have := congrArg (fun y : O A => y.1.1) this
    simp only [hgE_t .pZ1 rfl p hp, hgE_t .pZ2 rfl q hq] at this
    exact absurd this (by decide)

end Main

/-- **The reduction**: 3-colorability reduces to testing tree pattern transformations with
interval variables. -/
noncomputable def reduction : ThreeCol ≤ʳᶠᵒ[≤] (wellFormed ⊓ problem) where
  Tag := HT
  dim := 2
  toRelInterpretation := interp
  dom_nonempty := fun A _ _ _ _ => by
    obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
    exact ⟨.bR, ![m, m], (dom_iff _ _).mpr (dom_mm m hm .bR rfl)⟩
  correct := fun A _ _ _ _ => by
    obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
    rw [DecisionProblem.min_holds]
    have hwf : wellFormed (O A) := wf_O
    have : Finite (O A) := interp.mapRel_finite A
    obtain ⟨S, e, hw⟩ := present (O A) hwf
    change ThreeColorable A ↔ wellFormed (O A) ∧ Spec.Holds (O A)
    rw [holds_O hw e m hm]
    exact ⟨fun h => ⟨hwf, h⟩, fun h => h.2⟩

/-- NP-hardness. -/
theorem hard : NP.Hard (wellFormed ⊓ problem) :=
  NP.hard_of_relOrderedReduction reduction threeCol_NP_hard

end PF.Hard
