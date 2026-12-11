import Proof.MemComp2

/-!
# Membership in NP: completeness of the certificate
-/

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

namespace PF

section PlabKinds

variable {S : FinPresentation L}

theorem plab_eq_nodeVar {x : Fin S.card} {n : ℕ} (h : plabOf S x = .nodeVar n) : kN S x := by
  unfold plabOf at h; split_ifs at h with h1 h2 <;> simp_all [kN]

theorem plab_eq_treeVar {x : Fin S.card} {n : ℕ} (h : plabOf S x = .treeVar n) : kT S x := by
  unfold plabOf at h; split_ifs at h with h1 h2 h3 <;> simp_all [kT]

theorem plab_eq_intVar {x : Fin S.card} {n : ℕ} (h : plabOf S x = .intVar n) : kI S x := by
  unfold plabOf at h; split_ifs at h with h1 h2 h3 h4 <;> simp_all [kI]

end PlabKinds

section Complete

open Classical

variable {S : FinPresentation L} (hw : WF S)
include hw

omit hw in
theorem idx_getElem {l : List (Fin S.card)} (hl : l.Pairwise (· < ·)) {i : ℕ} (hi : i < l.length) :
    l.idxOf l[i] = i := List.Nodup.idxOf_getElem hl.nodup i hi

/-- **Completeness of the certificate.** -/
theorem complete (h : IsYes (decodeStd S)) :
    ∃ (Y Y' : Fin S.card → Prop) (M E SI C : Fin S.card → Fin S.card → Prop)
      (W : Fin S.card → Fin S.card → Fin S.card → Fin S.card → Prop), KS S Y Y' M E SI C W := by
  obtain ⟨rB, rH, rS, rT, hB, hH, hS, hT, hdec⟩ := decodeStd_eq hw
  rw [hdec] at h
  obtain ⟨hWB, hWH, hvars, θ, v, hMB, hMH, s', hs', hrep⟩ := h
  have hMB' := hMB
  obtain ⟨s, hs, -⟩ := hMB'
  rw [subtreeAt_tau hw] at hs hs'
  obtain ⟨yv, hyv⟩ : ∃ yv, nodeAt S rS v = some yv := by
    cases hy : nodeAt S rS v with
    | none => rw [hy] at hs; simp at hs
    | some y => exact ⟨y, rfl⟩
  obtain ⟨yv', hyv'⟩ : ∃ yv', nodeAt S rT v = some yv' := by
    cases hy : nodeAt S rT v with
    | none => rw [hy] at hs'; simp at hs'
    | some y => exact ⟨y, rfl⟩
  rw [hyv', Option.map_some, Option.some.injEq] at hs'
  subst hs'
  -- notation
  have MM := mr_match hw hB hH hS hT hyv hyv' hWB hWH hMB hMH
  have MS := mr_sing hw hB hH hS hT hyv hyv' hWB hWH hMB hMH
  have MBk := mr_block hw hB hH hS hT hyv hyv' hWB hWH hMB hMH
  have hl := c_leaves hw hB hH hWB hWH
  have hne := rB_ne_rH hB hH
  have hpatI : ∀ u, kI S u → Bd S u ∨ Hd S u := by
    intro u hu
    rcases (hw.kind_iff u).mpr (by simp [hu]) with h | h
    · exact Or.inl ((hw.body_iff u).mpr h)
    · exact Or.inr ((hw.head_iff u).mpr h)
  have hmatch : ∀ u x, (Mrel θ rB rH yv yv') u x → (kS S u ∨ kN S u) → Matches θ (tau S (plabOf S) u) ((tau S (numOf S)) x) :=
    fun u x h hk => (MM u x h).2 (kind_excl hw hk)
  have hsf : ∀ u x, (Mrel θ rB rH yv yv') u x → (kS S u ∨ kN S u) → _ := fun u x h hk =>
    seg_facts hw (hmatch u x h hk) hk (fun k _ h => hl k (Or.inr h))
  refine ⟨(· = yv), (· = yv'), (Mrel θ rB rH yv yv'), fun x z => (tau S (numOf S)) x = (tau S (numOf S)) z,
    fun c c' => ∃ p p', Ch S p c ∧ Ch S p' c' ∧ (kids S p).idxOf c = (kids S p').idxOf c',
    fun x x' => ∃ p, p <+: v ∧ nodeAt S rS p = some x ∧ nodeAt S rT p = some x',
    fun u₁ u₂ c₁ c₂ => kI S u₁ ∧ kI S u₂ ∧ NumEq S u₁ u₂ ∧ (Mrel θ rB rH yv yv') u₁ c₁ ∧ (Mrel θ rB rH yv yv') u₂ c₂ ∧
      (block (Mrel θ rB rH yv yv') u₁).idxOf c₁ = (block (Mrel θ rB rH yv yv') u₂).idxOf c₂, ?_⟩
  -- facts on the roots
  have hrootB : ∀ x, (Mrel θ rB rH yv yv') rB x ↔ x = yv := by
    intro x
    rw [mrel_iff hw]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨pu, hpu, -⟩)
      · exact h
      · exact absurd h hne
      · exact absurd hpu (hB.2.1 pu)
    · intro h; exact Or.inl ⟨rfl, h⟩
  have hrootH : ∀ x, (Mrel θ rB rH yv yv') rH x ↔ x = yv' := by
    intro x
    rw [mrel_iff hw]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨pu, hpu, -⟩)
      · exact absurd h.symm hne
      · exact h
      · exact absurd hpu (hH.2.1 pu)
    · intro h; exact Or.inr (Or.inl ⟨rfl, h⟩)
  have hnonroot : ∀ u c, (Mrel θ rB rH yv yv') u c → (∃ z, Ch S z u) →
      ∃ pu, Ch S pu u ∧ ∃ pc, (Mrel θ rB rH yv yv') pu pc ∧ c ∈ segOf θ pu pc u := by
    intro u c h ⟨z, hz⟩
    rw [mrel_iff hw] at h
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | h
    · exact absurd hz (hB.2.1 z)
    · exact absurd hz (hH.2.1 z)
    · exact h
  -- the blocks of two occurrences of an interval variable
  have hblk : ∀ u₁ u₂, kI S u₁ → kI S u₂ → NumEq S u₁ u₂ →
      (block (Mrel θ rB rH yv yv') u₁).map (tau S (numOf S)) = (block (Mrel θ rB rH yv yv') u₂).map (tau S (numOf S)) := by
    intro u₁ u₂ h₁ h₂ hn
    rw [MBk u₁ (hpatI u₁ h₁) h₁, MBk u₂ (hpatI u₂ h₂) h₂, (numEq_iff hw _ _).mp hn]
  -- the replacement
  have hsub : ∀ p, ((tau S (numOf S)) rS).subtreeAt p = (nodeAt S rS p).map (tau S (numOf S)) := fun p => subtreeAt_tau hw _ p rS
  have hsubT : ∀ p, ((tau S (numOf S)) rT).subtreeAt p = (nodeAt S rT p).map (tau S (numOf S)) := fun p => subtreeAt_tau hw _ p rT
  exact {
    yex := ⟨yv, rfl⟩
    ysrc := fun y hy => by
      subst hy
      exact (hw.src_iff _).mpr ((desc_srt hw (nodeAt_desc hw v rS _ hyv).1).symm.trans hS.1)
    yuniq := fun y y' h h' => h.trans h'.symm
    yex' := ⟨yv', rfl⟩
    ytgt := fun y hy => by
      subst hy
      exact (hw.tgt_iff _).mpr ((desc_srt hw (nodeAt_desc hw v rT _ hyv').1).symm.trans hT.1)
    yuniq' := fun y y' h h' => h.trans h'.symm
    mtyp := fun u x h => (MM u x h).1
    mrootB := fun u x hu hp => by
      rw [hB.2.2 u ((hw.body_iff u).mp hu) hp]; exact hrootB x
    mrootH := fun u x hu hp => by
      rw [hH.2.2 u ((hw.head_iff u).mp hu) hp]; exact hrootH x
    ivrootB := fun u y hu hp hI hy => by
      have e := hB.2.2 u ((hw.body_iff u).mp hu) hp
      rw [e] at hI
      have := ((root_match hw hMB hyv (fun h => hl _ (Or.inr h))).1 hI).1
      rw [hy]
      exact ((nodeAt_desc hw v rS yv hyv).2 this).2
    ivrootH := fun u y hu hp hI hy => by
      have e := hH.2.2 u ((hw.head_iff u).mp hu) hp
      rw [e] at hI
      have := ((root_match hw hMH hyv' (fun h => hl _ (Or.inr h))).1 hI).1
      rw [hy]
      exact ((nodeAt_desc hw v rT yv' hyv').2 this).2
    mpar := fun u c h hz => by
      obtain ⟨pu, hpu, pc, hpc, hc⟩ := hnonroot u c h hz
      exact ⟨pu, pc, hpu, mem_segOf θ hc, hpc⟩
    msing := fun u c c' h h' hI => MS u c c' h h' hI
    mcover := fun u x c h hk hc => by
      obtain ⟨hf, -⟩ := hsf u x h hk
      have hcm : c ∈ (segs θ (kids S u) (kids S x)).flatten := by
        rw [hf]; exact (mem_kids S).mpr hc
      obtain ⟨l, hl', hcl⟩ := List.mem_flatten.mp hcm
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl'
      have hi' : i < (kids S u).length := by rwa [segs_length] at hi
      refine ⟨(kids S u)[i], (mem_kids S).mp (List.getElem_mem hi'), ?_⟩
      rw [mrel_iff hw]
      refine Or.inr (Or.inr ⟨u, (mem_kids S).mp (List.getElem_mem hi'), x, h, ?_⟩)
      rw [segOf_eq θ (List.getElem_mem hi')]
      simp only [idx_getElem (kids_pairwise S u) hi']
      exact hcl
    mne := fun u x u' h hk hu' hI => by
      obtain ⟨-, h2⟩ := hsf u x h hk
      obtain ⟨c, hc, -⟩ := (h2 u' ((mem_kids S).mpr hu')).2 hI
      have hcm : c ∈ segOf θ u x u' := by rw [hc]; simp
      refine ⟨c, mem_segOf θ hcm, ?_⟩
      rw [mrel_iff hw]
      exact Or.inr (Or.inr ⟨u, hu', x, h, hcm⟩)
    mmono := fun u₁ u₂ c₁ c₂ h₁ h₂ hlt ⟨z, hz₁, hz₂⟩ => by
      obtain ⟨pu₁, hpu₁, pc₁, hpc₁, hc₁⟩ := hnonroot u₁ c₁ h₁ ⟨z, hz₁⟩
      obtain ⟨pu₂, hpu₂, pc₂, hpc₂, hc₂⟩ := hnonroot u₂ c₂ h₂ ⟨z, hz₂⟩
      rw [hw.par_uniq _ _ _ hpu₁ hz₁] at hpc₁ hc₁
      rw [hw.par_uniq _ _ _ hpu₂ hz₂] at hpc₂ hc₂
      have hpat : Bd S z ∨ Hd S z := mr_pat hw hB hH hS hT hyv hyv' hWB hWH hMB hMH z pc₁ hpc₁
      have hk := mr_kind hw hB hH hWB hWH hpat hz₁
      have e := MS z pc₁ pc₂ hpc₁ hpc₂ (kind_excl hw hk)
      rw [← e] at hc₂
      obtain ⟨hf, -⟩ := hsf z pc₁ hpc₁ hk
      obtain ⟨hp, -⟩ := segs_pairwise (kids_pairwise S pc₁) hf
      have hm₁ := (mem_kids S).mpr hz₁
      have hm₂ := (mem_kids S).mpr hz₂
      rw [segOf_eq θ hm₁] at hc₁
      rw [segOf_eq θ hm₂] at hc₂
      have hi := (idxOf_lt_iff (kids_pairwise S z) hm₁ hm₂).mp hlt
      exact List.pairwise_iff_getElem.mp hp _ _ _ _ hi c₁ hc₁ c₂ hc₂
    msym := fun u x h hk => by
      have hm := hmatch u x h (Or.inl hk)
      rw [tau_eq hw _ u, plab_kS hw u hk] at hm
      obtain ⟨ds, hds, -⟩ := inv_sym hm
      rw [tau_eq hw] at hds
      exact (numEq_iff hw _ _).mpr (OTree.node.inj hds).1.symm
    leaves := fun u z hk hc => by
      have := hl u hk
      have hm : z ∈ kids S u := (mem_kids S).mpr hc
      rw [this] at hm
      simp at hm
    cnv := fun u₁ u₂ x₁ x₂ h₁ h₂ hn hm₁ hm₂ => by
      have m₁ := hmatch u₁ x₁ hm₁ (Or.inr h₁)
      have m₂ := hmatch u₂ x₂ hm₂ (Or.inr h₂)
      rw [tau_eq hw _ u₁, plab_kN hw u₁ h₁] at m₁
      rw [tau_eq hw _ u₂, plab_kN hw u₂ h₂] at m₂
      obtain ⟨ds₁, hd₁, -⟩ := inv_nvar m₁
      obtain ⟨ds₂, hd₂, -⟩ := inv_nvar m₂
      rw [tau_eq hw] at hd₁ hd₂
      rw [numEq_iff hw, (OTree.node.inj hd₁).1, (OTree.node.inj hd₂).1, (numEq_iff hw _ _).mp hn]
    ctv := fun u₁ u₂ x₁ x₂ h₁ h₂ hn hm₁ hm₂ => by
      have m₁ := (MM u₁ x₁ hm₁).2 (fun h => (hw.kind_tvar u₁ h₁) h)
      have m₂ := (MM u₂ x₂ hm₂).2 (fun h => (hw.kind_tvar u₂ h₂) h)
      rw [tau_eq hw _ u₁, plab_kT hw u₁ h₁] at m₁
      rw [tau_eq hw _ u₂, plab_kT hw u₂ h₂] at m₂
      show (tau S (numOf S)) x₁ = (tau S (numOf S)) x₂
      rw [(inv_tvar m₁).2, (inv_tvar m₂).2, (numEq_iff hw _ _).mp hn]
    civ₁ := fun u₁ u₂ c₁ h₁ h₂ hn hm => by
      have hb := hblk u₁ u₂ h₁ h₂ hn
      have hlen : (block (Mrel θ rB rH yv yv') u₁).length = (block (Mrel θ rB rH yv yv') u₂).length := by
        simpa using congrArg List.length hb
      have hc := (mem_block u₁ c₁).mpr hm
      have hi := List.idxOf_lt_length_of_mem hc
      refine ⟨(block (Mrel θ rB rH yv yv') u₂)[(block (Mrel θ rB rH yv yv') u₁).idxOf c₁]'(by omega), h₁, h₂, hn, hm,
        (mem_block _ _).mp (List.getElem_mem _), ?_⟩
      rw [idx_getElem (block_pairwise u₂)]
    civ₂ := fun u₁ u₂ c₂ h₁ h₂ hn hm => by
      have hb := hblk u₁ u₂ h₁ h₂ hn
      have hlen : (block (Mrel θ rB rH yv yv') u₁).length = (block (Mrel θ rB rH yv yv') u₂).length := by
        simpa using congrArg List.length hb
      have hc := (mem_block u₂ c₂).mpr hm
      have hi := List.idxOf_lt_length_of_mem hc
      refine ⟨(block (Mrel θ rB rH yv yv') u₁)[(block (Mrel θ rB rH yv yv') u₂).idxOf c₂]'(by omega), h₁, h₂, hn,
        (mem_block _ _).mp (List.getElem_mem _), hm, ?_⟩
      rw [idx_getElem (block_pairwise u₁)]
    wdef := fun u₁ u₂ c₁ c₂ ⟨h₁, h₂, hn, hm₁, hm₂, hidx⟩ => by
      have hb := hblk u₁ u₂ h₁ h₂ hn
      have hc₁ := (mem_block u₁ c₁).mpr hm₁
      have hc₂ := (mem_block u₂ c₂).mpr hm₂
      have hi₁ := List.idxOf_lt_length_of_mem hc₁
      have hi₂ := List.idxOf_lt_length_of_mem hc₂
      have g₁ : (block (Mrel θ rB rH yv yv') u₁)[(block (Mrel θ rB rH yv yv') u₁).idxOf c₁] = c₁ := List.getElem_idxOf hi₁
      have g₂ : (block (Mrel θ rB rH yv yv') u₂)[(block (Mrel θ rB rH yv yv') u₂).idxOf c₂] = c₂ := List.getElem_idxOf hi₂
      have hfirst : ∀ u c, (Mrel θ rB rH yv yv') u c → ((∀ d, (Mrel θ rB rH yv yv') u d → ¬ d < c) ↔ (block (Mrel θ rB rH yv yv') u).idxOf c = 0) := by
        intro u c hm
        rw [← first_iff (block_pairwise u) ((mem_block u c).mpr hm)]
        constructor
        · intro h d hd; exact h d ((mem_block _ _).mp hd)
        · intro h d hd; exact h d ((mem_block _ _).mpr hd)
      refine ⟨hm₁, hm₂, ?_, ?_, ?_⟩
      · show (tau S (numOf S)) c₁ = (tau S (numOf S)) c₂
        have e1 : ((block (Mrel θ rB rH yv yv') u₁).map (tau S (numOf S)))[(block (Mrel θ rB rH yv yv') u₁).idxOf c₁]? =
            some ((tau S (numOf S)) c₁) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hi₁, g₁]; rfl
        have e2 : ((block (Mrel θ rB rH yv yv') u₂).map (tau S (numOf S)))[(block (Mrel θ rB rH yv yv') u₂).idxOf c₂]? =
            some ((tau S (numOf S)) c₂) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hi₂, g₂]; rfl
        rw [hb, hidx, e2] at e1
        exact (Option.some.inj e1).symm
      · rw [hfirst u₁ c₁ hm₁, hfirst u₂ c₂ hm₂, hidx]
      · rintro ⟨d, hd, hlt⟩
        have hk : (block (Mrel θ rB rH yv yv') u₁).idxOf c₁ ≠ 0 := by
          intro h0
          exact (hfirst u₁ c₁ hm₁).mpr h0 d hd hlt
        obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have hk₁ : k < (block (Mrel θ rB rH yv yv') u₁).length := by omega
        have hk₂ : k < (block (Mrel θ rB rH yv yv') u₂).length := by omega
        have hp₁ := (pred_iff (block_pairwise u₁) hc₁ (List.getElem_mem hk₁)).mpr
          (by rw [idx_getElem (block_pairwise u₁)]; omega)
        have hp₂ := (pred_iff (block_pairwise u₂) hc₂ (List.getElem_mem hk₂)).mpr
          (by rw [idx_getElem (block_pairwise u₂)]; omega)
        refine ⟨(block (Mrel θ rB rH yv yv') u₁)[k], (block (Mrel θ rB rH yv yv') u₂)[k],
          ⟨(mem_block _ _).mp (List.getElem_mem hk₁), hp₁.1,
            fun e he => hp₁.2 e ((mem_block _ _).mpr he)⟩,
          ⟨(mem_block _ _).mp (List.getElem_mem hk₂), hp₂.1,
            fun e he => hp₂.2 e ((mem_block _ _).mpr he)⟩,
          h₁, h₂, hn, (mem_block _ _).mp (List.getElem_mem hk₁),
          (mem_block _ _).mp (List.getElem_mem hk₂), ?_⟩
        rw [idx_getElem (block_pairwise u₁), idx_getElem (block_pairwise u₂)]
    sidef := fun c c' ⟨p, p', hp, hp', hidx⟩ => by
      have hc := (mem_kids S).mpr hp
      have hc' := (mem_kids S).mpr hp'
      have hfirst : ∀ q c, Ch S q c → ((∀ q' d, Ch S q' c → Ch S q' d → ¬ d < c) ↔
          (kids S q).idxOf c = 0) := by
        intro q c hq
        rw [← first_iff (kids_pairwise S q) ((mem_kids S).mpr hq)]
        constructor
        · intro h d hd; exact h q d hq ((mem_kids S).mp hd)
        · intro h q' d hq' hd
          rw [hw.par_uniq _ _ _ hq' hq] at hd
          exact h d ((mem_kids S).mpr hd)
      refine ⟨⟨p, hp⟩, ⟨p', hp'⟩, ?_, ?_⟩
      · rw [hfirst p c hp, hfirst p' c' hp', hidx]
      · rintro ⟨q, d, hq, hd, hlt⟩
        rw [hw.par_uniq _ _ _ hq hp] at hd
        have hk : (kids S p).idxOf c ≠ 0 := by
          intro h0
          exact (hfirst p c hp).mpr h0 p d hp hd hlt
        obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have hk₁ : k < (kids S p).length := by
          have := List.idxOf_lt_length_of_mem hc; omega
        have hk₂ : k < (kids S p').length := by
          have := List.idxOf_lt_length_of_mem hc'; omega
        have hp₁ := (pred_iff (kids_pairwise S p) hc (List.getElem_mem hk₁)).mpr
          (by rw [idx_getElem (kids_pairwise S p)]; omega)
        have hp₂ := (pred_iff (kids_pairwise S p') hc' (List.getElem_mem hk₂)).mpr
          (by rw [idx_getElem (kids_pairwise S p')]; omega)
        refine ⟨(kids S p)[k], (kids S p')[k],
          ⟨p, hp, (mem_kids S).mp (List.getElem_mem hk₁), hp₁.1,
            fun e he => hp₁.2 e ((mem_kids S).mpr he)⟩,
          ⟨p', hp', (mem_kids S).mp (List.getElem_mem hk₂), hp₂.1,
            fun e he => hp₂.2 e ((mem_kids S).mpr he)⟩,
          p, p', (mem_kids S).mp (List.getElem_mem hk₁), (mem_kids S).mp (List.getElem_mem hk₂), ?_⟩
        rw [idx_getElem (kids_pairwise S p), idx_getElem (kids_pairwise S p')]
    edef := fun x z hxz => by
      have hlab := congrArg OTree.label hxz
      have hch := congrArg OTree.children hxz
      simp only [label_tau hw, children_tau hw] at hlab hch
      have hlen : (kids S x).length = (kids S z).length := by simpa using congrArg List.length hch
      refine ⟨(numEq_iff hw _ _).mpr hlab, ?_, ?_⟩
      · intro c hc
        have hm := (mem_kids S).mpr hc
        have hi := List.idxOf_lt_length_of_mem hm
        have g := List.getElem_idxOf hi
        refine ⟨(kids S z)[(kids S x).idxOf c]'(by omega), (mem_kids S).mp (List.getElem_mem _),
          ⟨x, z, hc, (mem_kids S).mp (List.getElem_mem _), by
            rw [idx_getElem (kids_pairwise S z)]⟩, ?_⟩
        have := congrArg (fun l => l[(kids S x).idxOf c]?) hch
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi, g,
          List.getElem?_eq_getElem (show (kids S x).idxOf c < (kids S z).length by omega),
          Option.map_some, Option.some.injEq] at this
        exact this
      · intro c' hc'
        have hm := (mem_kids S).mpr hc'
        have hi := List.idxOf_lt_length_of_mem hm
        refine ⟨(kids S x)[(kids S z).idxOf c']'(by omega), (mem_kids S).mp (List.getElem_mem _),
          x, z, (mem_kids S).mp (List.getElem_mem _), hc', by
            rw [idx_getElem (kids_pairwise S x)]⟩
    croot := fun x x' hx hpx hx' hpx' => by
      rw [hS.2.2 x ((hw.src_iff x).mp hx) hpx, hT.2.2 x' ((hw.tgt_iff x').mp hx') hpx']
      exact ⟨[], List.nil_prefix, rfl, rfl⟩
    cY := fun x x' ⟨p, ⟨q, hq⟩, h1, h2⟩ hY => by
      subst hY
      have hq0 : q = [] := by
        by_contra hne'
        have := hyv
        rw [← hq, nodeAt_append, h1, Option.bind_some] at this
        have := ((nodeAt_desc hw q _ _ this).2 hne').1
        exact lt_irrefl _ this
      subst hq0
      rw [List.append_nil] at hq
      subst hq
      rw [hyv'] at h2
      exact (Option.some.inj h2).symm
    cstep := fun x x' ⟨p, ⟨q, hq⟩, h1, h2⟩ hY => by
      subst hq
      cases q with
      | nil =>
        rw [List.append_nil] at hyv
        rw [hyv] at h1
        exact absurd (Option.some.inj h1).symm hY
      | cons j r =>
        -- the child on the path
        have hc : ∃ c, (kids S x)[j]? = some c := by
          have := hyv
          rw [nodeAt_append, h1, Option.bind_some, nodeAt] at this
          cases hc : (kids S x)[j]? with
          | none => rw [hc] at this; simp at this
          | some c => exact ⟨c, rfl⟩
        obtain ⟨c, hcj⟩ := hc
        have hj : j < (kids S x).length := (List.getElem?_eq_some_iff.mp hcj).1
        have hgj : (kids S x)[j] = c := (List.getElem?_eq_some_iff.mp hcj).2
        -- the replacement at `x`
        have hrx : (tau S (numOf S)) x' = ((tau S (numOf S)) x).replaceAt (j :: r) ((tau S (numOf S)) yv') := by
          have e1 := hsubT p
          rw [h2, Option.map_some] at e1
          have e2 := subtreeAt_replaceAt ((tau S (numOf S)) rS) p (j :: r) ((tau S (numOf S)) yv')
            (by rw [hsub p, h1]; rfl)
          rw [← hrep, e1, hsub p, h1, Option.map_some, Option.map_some] at e2
          exact Option.some.inj e2
        rw [tau_eq hw _ x', tau_eq hw _ x, OTree.replaceAt] at hrx
        have hnum := (OTree.node.inj hrx).1
        have hkids := (OTree.node.inj hrx).2
        have hlen : (kids S x').length = (kids S x).length := by
          simpa using congrArg List.length hkids
        have hoff : ∀ i (hi : i < (kids S x).length) (hi' : i < (kids S x').length), i ≠ j →
            (tau S (numOf S)) (kids S x)[i] = (tau S (numOf S)) (kids S x')[i] := by
          intro i hi hi' hij
          have := congrArg (fun l => l[i]?) hkids
          simp only [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_eq_getElem hi,
            List.getElem?_eq_getElem hi', Option.map_some, if_neg hij, Option.some.injEq] at this
          exact this.symm
        have hj' : j < (kids S x').length := by omega
        refine ⟨(numEq_iff hw _ _).mpr hnum.symm, ?_, ?_, c, (kids S x')[j], ?_, ?_, ?_, ?_, ?_⟩
        · intro d hd
          have hm := (mem_kids S).mpr hd
          have hi := List.idxOf_lt_length_of_mem hm
          exact ⟨(kids S x')[(kids S x).idxOf d]'(by omega), (mem_kids S).mp (List.getElem_mem _),
            x, x', hd, (mem_kids S).mp (List.getElem_mem _), by
              rw [idx_getElem (kids_pairwise S x')]⟩
        · intro d' hd'
          have hm := (mem_kids S).mpr hd'
          have hi := List.idxOf_lt_length_of_mem hm
          exact ⟨(kids S x)[(kids S x').idxOf d']'(by omega), (mem_kids S).mp (List.getElem_mem _),
            x, x', (mem_kids S).mp (List.getElem_mem _), hd', by
              rw [idx_getElem (kids_pairwise S x)]⟩
        · rw [← hgj]; exact (mem_kids S).mp (List.getElem_mem _)
        · exact (mem_kids S).mp (List.getElem_mem _)
        · refine ⟨x, x', (by rw [← hgj]; exact (mem_kids S).mp (List.getElem_mem _)),
            (mem_kids S).mp (List.getElem_mem _), ?_⟩
          rw [← hgj, idx_getElem (kids_pairwise S x), idx_getElem (kids_pairwise S x')]
        · refine ⟨p ++ [j], ⟨r, by simp⟩, ?_, ?_⟩
          · rw [nodeAt_append, h1, Option.bind_some, nodeAt, hcj]; rfl
          · rw [nodeAt_append, h2, Option.bind_some, nodeAt, List.getElem?_eq_getElem hj']; rfl
        · intro d d' hd hd' ⟨q, q', hq, hq', hidx⟩ hdc
          rw [hw.par_uniq _ _ _ hq hd] at hidx
          rw [hw.par_uniq _ _ _ hq' hd'] at hidx
          have hm := (mem_kids S).mpr hd
          have hm' := (mem_kids S).mpr hd'
          have hi := List.idxOf_lt_length_of_mem hm
          have hi' := List.idxOf_lt_length_of_mem hm'
          have g := List.getElem_idxOf hi
          have g' := List.getElem_idxOf hi'
          have hij : (kids S x).idxOf d ≠ j := by
            intro h
            apply hdc
            rw [← g, ← hgj]
            simp only [h]
          have := hoff _ hi (by omega) hij
          simp only [g] at this
          rw [this]
          have hd' : (kids S x')[(kids S x).idxOf d]'(by omega) = d' := by
            simp only [hidx]; exact g'
          rw [hd']
    hvars := fun u hu hk => by
      have hvar : (plabOf S u).IsVar := by
        rcases hk with h | h | h
        · rw [plab_kN hw u h]; trivial
        · rw [plab_kT hw u h]; trivial
        · rw [plab_kI hw u h]; trivial
      have hmem := (mem_labels hw (plabOf S) rH (plabOf S u)).mpr
        ⟨u, desc_root hw hH u ((hw.head_iff u).mp hu), rfl⟩
      obtain ⟨u', hu', he⟩ := (mem_labels hw (plabOf S) rB _).mp (hvars _ hmem hvar)
      have hBu : Bd S u' := (hw.body_iff u').mpr ((desc_srt hw hu').symm.trans hB.1)
      refine ⟨u', hBu, ?_, ?_, ?_, ?_⟩
      · constructor
        · intro h; rw [plab_kN hw u h] at he; exact plab_eq_nodeVar he.symm
        · intro h; rw [plab_kN hw u' h] at he; exact plab_eq_nodeVar he
      · constructor
        · intro h; rw [plab_kT hw u h] at he; exact plab_eq_treeVar he.symm
        · intro h; rw [plab_kT hw u' h] at he; exact plab_eq_treeVar he
      · constructor
        · intro h; rw [plab_kI hw u h] at he; exact plab_eq_intVar he.symm
        · intro h; rw [plab_kI hw u' h] at he; exact plab_eq_intVar he
      · rw [numEq_iff hw]
        rcases hk with h | h | h
        · rw [plab_kN hw u h] at he
          rw [plab_kN hw u' (plab_eq_nodeVar he.symm)] at he
          simpa using he
        · rw [plab_kT hw u h] at he
          rw [plab_kT hw u' (plab_eq_treeVar he.symm)] at he
          simpa using he
        · rw [plab_kI hw u h] at he
          rw [plab_kI hw u' (plab_eq_intVar he.symm)] at he
          simpa using he }

end Complete

end PF
