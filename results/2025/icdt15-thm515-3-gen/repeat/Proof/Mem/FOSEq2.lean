import Proof.Mem.FOSEq1

/-!
# First-order shaped conditions: represented queries
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Mem

open Problem

variable {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

namespace PD

variable (P : PD W) (hP : P.Good) (r : Rep W)

/-- The template conditions of a representation. -/
def TmOK : Prop :=
  (∀ a1 a2, r.At a1 a2 → ∃ t, r.Tm a1 a2 t ∧ Rep.Annot P t) ∧
  (∀ a1 a2 t t', r.At a1 a2 → r.Tm a1 a2 t → r.Tm a1 a2 t' → t = t')

theorem tm_iff (htm : P.TmOK r) {a : W × W} (ha : r.At a.1 a.2) (t : W) :
    r.Tm a.1 a.2 t ↔ t = r.tmpl a := by
  obtain ⟨t0, ht0, -⟩ := htm.1 a.1 a.2 ha
  have hex : ∃ t, r.Tm a.1 a.2 t := ⟨t0, ht0⟩
  have h1 : r.Tm a.1 a.2 (r.tmpl a) := by simp only [Rep.tmpl, dif_pos hex]; exact hex.choose_spec
  exact ⟨fun h => htm.2 _ _ _ _ ha h h1, fun h => h ▸ h1⟩

theorem occR_iff (htm : P.TmOK r) (o : Occ W) : P.intf.OccR r o ↔ Rep.OccOK P r o := by
  simp only [Intf.OccR, Rep.OccOK, intf_iarg]
  constructor
  · rintro ⟨h1, t, ht, hb⟩
    exact ⟨h1, by rw [← (P.tm_iff r htm (a := (o.1, o.2.1)) h1 t).mp ht]; exact hb⟩
  · rintro ⟨h1, hb⟩
    exact ⟨h1, _, (P.tm_iff r htm (a := (o.1, o.2.1)) h1 _).mpr rfl, hb⟩

theorem tmOK_of_ok (hr : Rep.OK P r) : P.TmOK r := ⟨hr.tm_tot, hr.tm_fun⟩

include hP

theorem repOK_iff : P.intf.RepOK P.hq r ↔ Rep.OK P r := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have htm : P.TmOK r := ⟨fun a1 a2 h => by
      obtain ⟨t, ht, ha⟩ := h1 a1 a2 h; exact ⟨t, ht, (P.annot_iff hP t).mp ha⟩, h2⟩
    simp only [P.occR_iff r htm] at h3 h4 h5 h6 h7
    refine ⟨htm.1, h2, h3, h4, h5, h6, h7, h8,
      fun t ht t' ht' hne o o' => h9 t t' ht ht' hne o o', fun a a' ha ha' hne hs => ?_⟩
    apply h10 a.1 a.2 a'.1 a'.2 ha ha' hne
    obtain ⟨e1, e2, e3⟩ := hs
    refine ⟨_, _, (P.tm_iff r htm ha _).mpr rfl, (P.tm_iff r htm ha' _).mpr rfl, e1,
      (P.aritEq_iff hP _ _).mpr e2, ?_⟩
    exact (P.aligned_args_iff hP _ _ (fun b b' => r.VE (a.1, a.2, b) (a'.1, a'.2, b'))).mp e3
  · intro hr
    have htm := P.tmOK_of_ok r hr
    refine ⟨fun a1 a2 h => ?_, hr.tm_fun, ?_, ?_, ?_, ?_, ?_, hr.ans_fun,
      fun t t' ht ht' => hr.ans_nodup t ht t' ht', ?_⟩
    · obtain ⟨t, ht, ha⟩ := hr.tm_tot a1 a2 h; exact ⟨t, ht, (P.annot_iff hP t).mpr ha⟩
    · simp only [P.occR_iff r htm]; exact hr.ve_refl
    · simp only [P.occR_iff r htm]; exact hr.ve_symm
    · simp only [P.occR_iff r htm]; exact hr.ve_trans
    · simp only [P.occR_iff r htm]; exact hr.ans_tot
    · simp only [P.occR_iff r htm]; exact hr.ans_ok
    · rintro a1 a2 a1' a2' ha ha' hne ⟨t, t', ht, ht', e1, e2, e3⟩
      apply hr.nodup (a1, a2) (a1', a2') ha ha' hne
      rw [(P.tm_iff r htm (a := (a1, a2)) ha t).mp ht,
        (P.tm_iff r htm (a := (a1', a2')) ha' t').mp ht'] at e1 e2 e3
      refine ⟨e1, (P.aritEq_iff hP _ _).mp e2, ?_⟩
      exact (P.aligned_args_iff hP _ _ (fun b b' => r.VE (a1, a2, b) (a1', a2', b'))).mpr e3

variable {r}

theorem rel_iff (hr : Rep.OK P r) (o : Occ W) : (Rep.side P r).Rel o ↔ Rep.OccOK P r o :=
  ⟨Rep.rel_ok P r hr, fun h => Or.inl ((Rep.isSlot_iff P r).mpr h)⟩

theorem homR_iff (hr : Rep.OK P r) (h2 : W) (H : Occ W → W → Prop) :
    P.intf.HomR P.hq r h2 H ↔ HomRel (Rep.side P r) (P.SE h2) H := by
  have htm := P.tmOK_of_ok r hr
  have hve : ∀ o o', Rep.OccOK P r o → Rep.OccOK P r o' →
      (r.VE o o' ↔ Rep.rvar P r o = Rep.rvar P r o') := fun o o' ho ho' =>
    (Rep.rvar_eq_iff P r hr ho ho').symm
  constructor
  · rintro ⟨hf, ht, hat, hlen, hans⟩
    simp only [P.occR_iff r htm] at hf ht
    refine ⟨fun s s' w w' hs hs' he h h' => ?_, fun s hs => ht s ((Rep.isSlot_iff P r).mp hs),
      fun s hs => ht s ((P.rel_iff hP hr s).mp (Or.inr hs)), fun a ha => ?_, ?_, ?_⟩
    · have ho := (P.rel_iff hP hr s).mp hs
      have ho' := (P.rel_iff hP hr s').mp hs'
      exact hf s s' w w' ho ho' ((hve s s' ho ho').mpr he) h h'
    · simp only [Rep.side, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨tm, htm', t, ht1, ht2, ht3, ht4⟩ := hat a.1 a.2 ha
      rw [(P.tm_iff r htm ha tm).mp htm'] at ht2 ht3 ht4
      refine ⟨t, (P.side_ids _ _ _).mpr ⟨ht1, trivial⟩, ht2, ?_, ?_⟩
      · simp only [Rep.side, List.length_map]; exact (P.aritEq_iff hP _ _).mp ht3
      · intro j hj hj' w hw
        simp only [Rep.side, List.length_map] at hj
        simp only [Rep.side, List.getElem_map] at hw
        exact (P.aligned_args_iff hP _ t (fun b b' => ∀ w, H (a.1, a.2, b) w →
          P.val w = P.val b')).mpr ht4 j hj hj' w hw
    · simp only [Rep.side, List.length_map]; exact (P.tupEq_iff hP _ _).mp hlen
    · intro j hj hj' w hw
      simp only [Rep.side, List.length_map] at hj
      simp only [Rep.side, List.getElem_map] at hw
      have ht : (P.tl P.hq)[j] ∈ P.tl P.hq := List.getElem_mem _
      exact hans _ _ ht (List.getElem_mem hj')
        (by
          have hj2 : j < (P.tl h2).length := hj'
          show P.tIdx ((P.tl P.hq)[j]) = P.tIdx ((P.tl h2)[j]'hj2)
          rw [hP.tIdx_get, hP.tIdx_get]) _
        (Rep.ansOcc_spec P r hr ht).2 w hw
  · intro hH
    refine ⟨fun o o' w w' ho ho' he h h' => ?_, fun o ho => ?_, fun a1 a2 ha => ?_, ?_, ?_⟩
    · rw [P.occR_iff r htm] at ho ho'
      exact hH.func o o' w w' ((P.rel_iff hP hr o).mpr ho) ((P.rel_iff hP hr o').mpr ho')
        ((hve o o' ho ho').mp he) h h'
    · rw [P.occR_iff r htm] at ho
      exact hH.total o ((Rep.isSlot_iff P r).mpr ho)
    · obtain ⟨t, ht, hst, hl, hal⟩ := hH.atoms (a1, a2) (by simp [Rep.side, ha])
      refine ⟨_, (P.tm_iff r htm (a := (a1, a2)) ha _).mpr rfl, t, ?_, hst, ?_, ?_⟩
      · rw [P.side_ids] at ht; exact ht.1
      · simp only [Rep.side, List.length_map] at hl; exact (P.aritEq_iff hP _ _).mpr hl
      · refine (P.aligned_args_iff hP _ t (fun b b' => ∀ w, H (a1, a2, b) w →
          P.val w = P.val b')).mp ?_
        intro j hj hj' w hw
        have := hal j (by simpa [Rep.side] using hj) hj' w
        simp only [Rep.side, List.getElem_map] at this
        exact this hw
    · rw [P.tupEq_iff hP]
      have := hH.ansLen
      change ((P.tl P.hq).map (Rep.ansOcc P r)).length = (P.tl h2).length at this
      simpa using this
    · intro t t' ht ht' he o ho w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht'
      change P.tIdx _ = P.tIdx _ at he
      rw [hP.tIdx_get, hP.tIdx_get] at he
      subst he
      have hok := hr.ans_ok _ ht o ho
      obtain ⟨hoa, hoa'⟩ := Rep.ansOcc_spec P r hr ht
      obtain ⟨w'', hw''⟩ := hH.total _ ((Rep.isSlot_iff P r).mpr hoa)
      have e1 := hH.func o _ w w'' ((P.rel_iff hP hr o).mpr hok) ((P.rel_iff hP hr _).mpr hoa)
        ((hve _ _ hok hoa).mp (hr.ans_fun _ ht _ _ ho hoa')) hw hw''
      have e2 := hH.ans i (by simpa [Rep.side] using hi) hj w'' (by simpa [Rep.side] using hw'')
      exact e1.trans e2

theorem renR_iff (hr : Rep.OK P r) (Rho : Occ W → W → Prop) :
    P.intf.RenR P.hq r Rho ↔ RenRel (Rep.rvar P r) (Rep.OccOK P r) P.val P.QArg Rho := by
  have htm := P.tmOK_of_ok r hr
  have hve : ∀ o o', Rep.OccOK P r o → Rep.OccOK P r o' →
      (r.VE o o' ↔ Rep.rvar P r o = Rep.rvar P r o') := fun o o' ho ho' =>
    (Rep.rvar_eq_iff P r hr ho ho').symm
  simp only [Intf.RenR, P.occR_iff r htm, intf_same, qarg_iff P hP]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, fun o o' w w' h h' he => h2 o o' w w' h h' ?_, fun o o' w w' h h' he => ?_,
      fun o o' w h ho' he => h4 o o' w h ho' ?_, h5⟩
    · exact (hve o o' (h1 o w h).1 (h1 o' w' h').1).mpr he
    · exact (hve o o' (h1 o w h).1 (h1 o' w' h').1).mp (h3 o o' w w' h h' he)
    · exact (hve o o' (h1 o w h).1 ho').mpr he
  · intro hR
    refine ⟨hR.range, fun o o' w w' h h' he => hR.func o o' w w' h h' ?_,
      fun o o' w w' h h' he => ?_, fun o o' w h ho' he => hR.sclosed o o' w h ho' ?_, hR.tclosed⟩
    · exact (hve o o' (hR.range o w h).1 (hR.range o' w' h').1).mp he
    · exact (hve o o' (hR.range o w h).1 (hR.range o' w' h').1).mpr (hR.inj o o' w w' h h' he)
    · exact (hve o o' (hR.range o w h).1 ho').mp he

theorem rhoAnsR_iff (Rho : Occ W → W → Prop) : P.intf.RhoAnsR P.hq r Rho ↔ P.RhoAns r Rho := by
  simp only [Intf.RhoAnsR, RhoAns, intf_itl, intf_same]

theorem hitR_iff (hr : Rep.OK P r) (Rho : Occ W → W → Prop) (a : W × W) (ha : r.At a.1 a.2)
    (t : W) : P.intf.HitR r Rho a.1 a.2 t ↔ Hit P (Rep.side P r) Rho a t := by
  have htm := P.tmOK_of_ok r hr
  simp only [Intf.HitR, Hit, Rep.side, List.length_map, intf_same]
  constructor
  · rintro ⟨tm, htm', e1, e2, e3⟩
    rw [(P.tm_iff r htm ha tm).mp htm'] at e1 e2 e3
    refine ⟨e1, (P.aritEq_iff hP _ _).mp e2, fun j hj hj' => ?_⟩
    simp only [List.getElem_map]
    exact (P.aligned_args_iff hP _ t (fun b b' => ∃ w, Rho (a.1, a.2, b) w ∧
      P.val w = P.val b')).mpr e3 j hj hj'
  · rintro ⟨e1, e2, e3⟩
    refine ⟨_, (P.tm_iff r htm ha _).mpr rfl, e1, (P.aritEq_iff hP _ _).mpr e2, ?_⟩
    refine (P.aligned_args_iff hP _ t (fun b b' => ∃ w, Rho (a.1, a.2, b) w ∧
      P.val w = P.val b')).mp ?_
    intro j hj hj'
    have := e3 j hj hj'
    simpa using this

theorem hitP_iff (c2 : W → Prop) (rs : W → W → Prop) (a t : W) :
    P.intf.HitP rs a t ↔ Hit P (P.side P.hc c2) rs a t := by
  simp only [Intf.HitP, Hit, intf_same]
  rw [P.aritEq_iff hP]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact (P.aligned_args_iff hP a t (fun b b' => ∃ w, rs b w ∧ P.val w = P.val b')).symm

end PD

end Mem
