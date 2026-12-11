import Proof.Mem.FOS

/-!
# First-order shaped conditions: positional sides and the base conditions
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Mem

open Problem

variable {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

namespace PD

variable (P : PD W) (hP : P.Good)

include hP

open Classical in
theorem slotP_iff (h : W) (F : W → Prop) (p : W) :
    P.intf.SlotP h F p ↔ (P.side h F).IsSlot p := by
  simp only [Intf.SlotP, intf_ial, intf_iarg, Side.IsSlot, P.side_ids]
  constructor
  · rintro ⟨s, h1, h2, h3⟩; exact ⟨s, ⟨h1, h2⟩, h3⟩
  · rintro ⟨s, ⟨h1, h2⟩, h3⟩; exact ⟨s, h1, h2, h3⟩

theorem relP_iff (h : W) (F : W → Prop) (p : W) :
    P.intf.RelP h F p ↔ (P.side h F).Rel p := by
  rw [Intf.RelP, P.slotP_iff hP]; rfl

theorem qarg_iff (w : W) : P.intf.QArg P.hq w ↔ P.QArg w := Iff.rfl

open Classical in
theorem homP_iff (h1 : W) (F1 : W → Prop) (h2 : W) (F2 : W → Prop) (H : W → W → Prop) :
    P.intf.HomP h1 F1 h2 F2 H ↔ HomRel (P.side h1 F1) (P.side h2 F2) H := by
  constructor
  · rintro ⟨hf, ht, hta, hat, hlen, hans⟩
    refine ⟨fun s s' w w' hs hs' he h h' => ?_, fun s hs => ?_, fun s hs => ?_, fun a ha => ?_, ?_, ?_⟩
    · exact hf s s' w w' ((P.relP_iff hP _ _ _).mpr hs) ((P.relP_iff hP _ _ _).mpr hs') he h h'
    · exact ht s ((P.slotP_iff hP _ _ _).mpr hs)
    · exact hta s hs
    · rw [P.side_ids] at ha
      obtain ⟨t, h1t, h2t, hst, har, hal⟩ := hat a ha.1 ha.2
      refine ⟨t, (P.side_ids _ _ _).mpr ⟨h1t, h2t⟩, hst, (P.aritEq_iff hP _ _).mp har, ?_⟩
      intro j hj hj' w hw
      exact (P.aligned_args_iff hP a t (fun b b' => ∀ w, H b w → P.val w = P.val b')).mpr
        (fun b b' hb hb' he => hal b b' hb hb' he) j hj hj' w hw
    · exact (P.tupEq_iff hP _ _).mp hlen
    · intro j hj hj' w hw
      exact (P.aligned_tl_iff hP h1 h2 (fun t t' => ∀ w, H t w → P.val w = P.val t')).mpr
        (fun t t' ht ht' he => hans t t' ht ht' he) j hj hj' w hw
  · intro hH
    refine ⟨fun p p' w w' hp hp' he h h' => ?_, fun p hp => ?_, fun p hp => ?_,
      fun s hs hF => ?_, ?_, ?_⟩
    · exact hH.func p p' w w' ((P.relP_iff hP _ _ _).mp hp) ((P.relP_iff hP _ _ _).mp hp') he h h'
    · exact hH.total p ((P.slotP_iff hP _ _ _).mp hp)
    · exact hH.totalAns p hp
    · obtain ⟨t, ht, hst, hl, hal⟩ := hH.atoms s ((P.side_ids _ _ _).mpr ⟨hs, hF⟩)
      rw [P.side_ids] at ht
      refine ⟨t, ht.1, ht.2, hst, (P.aritEq_iff hP _ _).mpr hl, ?_⟩
      exact (P.aligned_args_iff hP s t (fun b b' => ∀ w, H b w → P.val w = P.val b')).mp hal
    · exact (P.tupEq_iff hP _ _).mpr hH.ansLen
    · exact (P.aligned_tl_iff hP h1 h2 (fun t t' => ∀ w, H t w → P.val w = P.val t')).mp hH.ans

theorem surjP_iff (h : W) (F : W → Prop) (H : W → W → Prop) :
    P.intf.SurjP h F H ↔ Surj (P.side h F) H := by
  simp only [Intf.SurjP, Surj, P.slotP_iff hP]; rfl

open Classical in
theorem atm_eq_iff (s s' : W) : P.atm s = P.atm s' ↔ P.val s = P.val s' ∧ P.intf.AritEq s s' ∧
    ∀ b b', b ∈ P.args s → b' ∈ P.args s' → P.aIdx b = P.aIdx b' → P.val b = P.val b' := by
  rw [P.aritEq_iff hP, ← P.aligned_args_iff hP s s' (fun b b' => P.val b = P.val b')]
  simp only [atm, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have hl : (P.args s).length = (P.args s').length := by
      have := congrArg List.length h2; simpa using this
    refine ⟨h1, hl, fun j hj hj' => ?_⟩
    have := congrArg (fun l => l[j]?) h2
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj',
      Option.map_some, Option.some.injEq] at this
    exact this
  · rintro ⟨h1, hl, h3⟩
    refine ⟨h1, List.ext_getElem (by simp [hl]) fun j hj hj' => ?_⟩
    simp only [List.length_map] at hj hj'
    simp only [List.getElem_map]
    exact h3 j hj hj'

open Classical in
theorem noDupP_iff (h : W) (F : W → Prop) : P.intf.NoDupP h F ↔ P.NoDupAt h F := by
  simp only [Intf.NoDupP, NoDupAt, Set.InjOn, Finset.mem_coe, P.side_ids]
  constructor
  · rintro hn s ⟨h1, h2⟩ s' ⟨h1', h2'⟩ he
    obtain ⟨e1, e2, e3⟩ := (P.atm_eq_iff hP s s').mp he
    exact hn s s' h1 h2 h1' h2' e1 e2 e3
  · intro hn s s' h1 h2 h1' h2' e1 e2 e3
    exact hn ⟨h1, h2⟩ ⟨h1', h2'⟩ ((P.atm_eq_iff hP s s').mpr ⟨e1, e2, e3⟩)

theorem renP_iff (rs : W → W → Prop) :
    P.intf.RenP P.hq rs ↔ RenRel P.val (fun _ => True) P.val P.QArg rs := by
  simp only [Intf.RenP, intf_same, qarg_iff P hP]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨fun s w h => ⟨trivial, h1 s w h⟩, fun s s' w w' h h' he => h2 s s' w w' h h' he,
      fun s s' w w' h h' he => h3 s s' w w' h h' he, fun s s' w h _ he => h4 s s' w h he,
      fun s w w' h hw he => h5 s w w' h hw he⟩
  · intro hR
    exact ⟨fun s w h => (hR.range s w h).2, hR.func, hR.inj,
      fun s s' w h he => hR.sclosed s s' w h trivial he, hR.tclosed⟩

theorem rsAnsP_iff (rs : W → W → Prop) : P.intf.RsAnsP P.hq P.hc rs ↔ P.RsAns rs := by
  rw [Intf.RsAnsP, P.tupEq_iff hP, RsAns]
  refine and_congr Iff.rfl ?_
  exact (P.aligned_tl_iff hP P.hc P.hq (fun t t' => ∃ w, rs t w ∧ P.val w = P.val t')).symm

/-! ### The instance and the candidate -/

theorem annot_iff (t : W) : P.intf.Annot P.hq t ↔ Rep.Annot P t := by
  simp only [Intf.Annot, Rep.Annot, intf_ial, intf_ip, intf_inn, List.mem_append]

theorem inLP_iff (h : W) : P.intf.InLP P.hq h ↔ InLanguage P.inst (P.cqOf h) := by
  simp only [Intf.InLP, InLanguage, IsCQ]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · rw [P.tupEq_iff hP]; simp [inst, cqOf]
  · simp only [cqOf, intf_itl, intf_same, intf_teq]
    rw [List.nodup_map_iff_inj_on (P.tl_nodup hP h)]
    constructor
    · intro hn t ht t' ht' he
      have := hn t t' ht ht' he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht'
      rw [hP.tIdx_get, hP.tIdx_get] at this
      subst this; rfl
    · intro hn t t' ht ht' he
      rw [hn t ht t' ht' he]
  · simp only [cqOf, intf_itl, intf_ial, intf_iarg, intf_same, List.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun t _ => ?_
    constructor
    · rintro ⟨s, b, hs, hb, he⟩
      exact ⟨P.atm s, ⟨s, hs, rfl⟩, List.mem_map.mpr ⟨b, hb, he⟩⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, hv⟩
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hv
      exact ⟨s, b, hs, hb, he⟩
  · simp only [P.annot_iff hP, P.aritEq_iff hP]
    simp only [cqOf, intf_ial, intf_same, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, P.mem_schema]
    refine forall₂_congr fun s _ => ?_
    constructor
    · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, h1, h2.symm, by simp [atm, h3]⟩
    · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, h1, h2.symm, by simpa [atm] using h3.symm⟩

theorem baseP_iff : P.intf.BaseP P.hq P.hc ↔
    (WellFormed P.inst ∧ InLanguage P.inst P.inst.candidate) := by
  simp only [Intf.BaseP, WellFormed]
  rw [P.inLP_iff hP, P.inLP_iff hP]
  have e2 : (∀ s s', P.intf.Annot P.hq s → P.intf.Annot P.hq s' → P.intf.same s s' →
      P.intf.AritEq s s') ↔ ∀ α ∈ annotatedAtoms P.inst, ∀ β ∈ annotatedAtoms P.inst,
        α.1 = β.1 → α.2.length = β.2.length := by
    simp only [P.annot_iff hP, P.aritEq_iff hP]
    simp only [P.mem_annotated, intf_same]
    constructor
    · rintro h α ⟨s, hs, rfl⟩ β ⟨s', hs', rfl⟩ he
      simpa [atm] using h s s' hs hs' he
    · intro h s s' hs hs' he
      simpa [atm] using h _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ he
  have e3 : (∀ e, P.intf.ip e ∨ P.intf.inn e → P.intf.TupEq e P.hq) ↔
      ∀ e ∈ P.inst.pos ++ P.inst.neg, e.tuple.length = P.inst.query.answer.length := by
    simp only [P.tupEq_iff hP]
    simp only [intf_ip, intf_inn, inst, List.mem_append, List.mem_map]
    constructor
    · rintro h e (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩)
      · simpa [exOf, cqOf] using h e' (Or.inl he')
      · simpa [exOf, cqOf] using h e' (Or.inr he')
    · rintro h e (he | he)
      · simpa [exOf, cqOf] using h _ (Or.inl ⟨e, he, rfl⟩)
      · simpa [exOf, cqOf] using h _ (Or.inr ⟨e, he, rfl⟩)
  rw [e2, e3]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩

end PD

end Mem
