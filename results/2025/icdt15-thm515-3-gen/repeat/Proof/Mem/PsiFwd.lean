import Proof.Mem.PsiBack

/-!
# From yes-instances to the semantic statement
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Mem

open Problem

variable {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

namespace PD

variable (P : PD W)

theorem psi_of_isYes (hP : P.Good) (hy : IsYes P.inst) :
    ∃ r1 : R1 W, ∀ r2 : R2 W, ∃ r3 : R3 W, P.Psi r1 r2 r3 := by
  classical
  obtain ⟨hwf, hcL, ⟨hfit, hcont⟩, hmin⟩ := hy
  have hqnd : P.inst.query.answer.Nodup := hwf.1.2.1
  have hcnd : P.inst.candidate.answer.Nodup := hcL.2.1
  have hclen : P.inst.candidate.answer.length = P.inst.query.answer.length := hcL.1
  obtain ⟨C1, C2, ρs, hc1, hc2, hρsA, hval⟩ :=
    Nat.sInf_mem (editDistValues_nonempty _ _ hqnd hcnd hclen)
  obtain ⟨hpk1, hnd1⟩ := P.pick_spec P.hq hc1.1
  obtain ⟨hpk2, hnd2⟩ := P.pick_spec P.hc hc2.1
  set c1 := P.pick P.hq C1
  set c2 := P.pick P.hc C2
  have hcore1 : IsCoreOf (P.cqOf P.hq) (P.side P.hq c1).facts := by rw [hpk1]; exact hc1
  have hcore2 : IsCoreOf (P.cqOf P.hc) (P.side P.hc c2).facts := by rw [hpk2]; exact hc2
  obtain ⟨hsurj1, h1, hh1⟩ := (P.isCoreOf_side_iff _ _).mp hcore1
  obtain ⟨hsurj2, h2, hh2⟩ := (P.isCoreOf_side_iff _ _).mp hcore2
  obtain ⟨hposF, hnegF⟩ := (P.fits_iff P.SC P.sc_facts.symm rfl).mp hfit
  obtain ⟨hcq, hhcq⟩ := (P.contained_iff' P.SC P.sc_facts.symm rfl).mp hcont
  choose hp hhp using hposF
  let rs : W → W → Prop := fun p w => True ∧ P.QArg w ∧ ρs (P.val p) = P.val w
  have hrs : RenRel P.val (fun _ => True) P.val P.QArg rs := renRel_of_compat ρs
  have hrsC : Compat P.val (fun _ => True) P.val P.QArg rs ρs := compat_of_def ρs
  have hrsA : P.RsAns rs := by
    have hl : (P.tl P.hc).length = (P.tl P.hq).length := by
      simpa [PD.inst, PD.cqOf] using hclen
    refine ⟨hl, fun i h1 h2 => ?_⟩
    have hρ2 : ((P.tl P.hc).map P.val).map ρs = (P.tl P.hq).map P.val := hρsA
    have := getElem_of_map_eq hρ2 i (by simpa using h1)
    simp only [List.getElem_map] at this
    obtain ⟨w, hw, hwv⟩ := P.qarg_of_answer hwf (List.getElem_mem h2)
    exact ⟨w, ⟨trivial, hw, by rw [this, hwv]⟩, hwv⟩
  let hp' : W → W → W → Prop := fun e => if he : e ∈ P.pos then hp e he else fun _ _ => False
  let r1 : R1 W := ⟨c1, c2, rs, hp', hcq, h1, h2⟩
  have hSstar : (P.Sstar r1).card = editDist P.inst.query P.inst.candidate := by
    rw [P.card_Sstar r1 hnd1 hnd2 hrsC hrs.range]
    change _ = sInf _
    rw [← hval, hpk1, hpk2]
  have hbase : (WellFormed P.inst ∧ InLanguage P.inst P.inst.candidate) := ⟨hwf, hcL⟩
  have hok1 : P.NoDupAt P.hq r1.c1 ∧ P.NoDupAt P.hc r1.c2 ∧
      HomRel P.SQ (P.side P.hq r1.c1) r1.h1 ∧ HomRel P.SC (P.side P.hc r1.c2) r1.h2 ∧
      (∀ e ∈ P.pos, HomRel P.SC (P.SE e) (r1.hp e)) ∧ HomRel P.SC P.SQ r1.hcq ∧
      RenRel P.val (fun _ => True) P.val P.QArg r1.rs ∧ P.RsAns r1.rs := by
    refine ⟨hnd1, hnd2, hh1, hh2, fun e he => ?_, hhcq, hrs, hrsA⟩
    show HomRel _ _ (hp' e)
    simp only [hp', dif_pos he]; exact hhp e he
  refine ⟨r1, fun r2 => ?_⟩
  have hok2 : (HomRel (P.side P.hq r1.c1) (P.side P.hq r1.c1) r2.e1 →
        Surj (P.side P.hq r1.c1) r2.e1) ∧
      (HomRel (P.side P.hc r1.c2) (P.side P.hc r1.c2) r2.e2 → Surj (P.side P.hc r1.c2) r2.e2) ∧
      (∀ e ∈ P.neg, ¬ HomRel P.SC (P.SE e) (r2.hn e)) :=
    ⟨hsurj1 _, hsurj2 _, fun e he => hnegF e he _⟩
  let r3₀ : R3 W := ⟨fun _ _ _ => False, fun _ _ => False, fun _ _ => False⟩
  by_cases hesc : ¬ Rep.OK P r2.rep ∨ (∃ e ∈ P.pos, ¬ HomRel (Rep.side P r2.rep) (P.SE e) (r2.Hp e)) ∨
      ¬ HomRel (Rep.side P r2.rep) P.SQ r2.Hc ∨
      ¬ RenRel (Rep.rvar P r2.rep) (Rep.OccOK P r2.rep) P.val P.QArg r2.Rho ∨
      ¬ P.RhoAns r2.rep r2.Rho
  · exact ⟨r3₀, hbase, hok1, hok2, Or.inl hesc⟩
  simp only [not_or, not_not, not_exists, not_and] at hesc
  obtain ⟨hok, hHp, hHc, hRho, hRhoA⟩ := hesc
  set q4 := Rep.cq P r2.rep
  have hq4f : canonicalFacts q4 = (Rep.side P r2.rep).facts := Rep.cf_cq P r2.rep
  have hq4a : q4.answer = (Rep.side P r2.rep).tuple := rfl
  have hq4L : InLanguage P.inst q4 := Rep.inL_cq P r2.rep hP hok
  by_cases hneg : ∃ e ∈ P.neg, ∃ H, HomRel (Rep.side P r2.rep) (P.SE e) H
  · obtain ⟨e, he, H, hH⟩ := hneg
    refine ⟨⟨fun e' => if e' = e then H else fun _ _ => False, fun _ _ => False, fun _ _ => False⟩,
      hbase, hok1, hok2, Or.inr (Or.inl ⟨e, he, ?_⟩)⟩
    simp only [if_pos]; exact hH
  by_cases hcore : IsCoreExample (Rep.side P r2.rep).facts (Rep.side P r2.rep).tuple
  swap
  · rw [isCoreExample_iff] at hcore
    push Not at hcore
    obtain ⟨N, hN, hns⟩ := hcore
    exact ⟨⟨fun _ _ _ => False, N, fun _ _ => False⟩, hbase, hok1, hok2,
      Or.inr (Or.inr (Or.inl ⟨hN, hns⟩))⟩
  -- the representation is a fitting generalization which is a core
  have hfit4 : Fits q4 P.inst.pos P.inst.neg :=
    (P.fits_iff _ hq4f hq4a).mpr ⟨fun e he => ⟨_, hHp e he⟩,
      fun e he H hH => hneg ⟨e, he, H, hH⟩⟩
  have hcont4 : Contained P.inst.query q4 := (P.contained_iff' _ hq4f hq4a).mpr ⟨_, hHc⟩
  have hge : editDist P.inst.query P.inst.candidate ≤ editDist P.inst.query q4 := by
    by_contra hlt
    push Not at hlt
    exact hmin ⟨q4, hq4L, ⟨hfit4, hcont4⟩, ⟨hlt.le, not_le.mpr hlt⟩⟩
  obtain ⟨ρ4, hρ4⟩ := exists_compat hRho (Finset.univ.image (Rep.rvar P r2.rep)) (fun s _ => by simp)
  have hρ4A : q4.answer.map ρ4 = P.inst.query.answer := by
    rw [hq4a]
    show List.map ρ4 (List.map (Rep.rvar P r2.rep) (List.map (Rep.ansOcc P r2.rep) (P.tl P.hq))) =
      List.map P.val (P.tl P.hq)
    simp only [List.map_map]
    apply List.map_congr_left
    intro t ht
    obtain ⟨ho, hans⟩ := Rep.ansOcc_spec P r2.rep hok ht
    obtain ⟨w, hw, hwv⟩ := hRhoA t ht _ hans
    simp only [Function.comp_apply]
    rw [(hρ4 _ _ ho (hRho.range _ _ hw).2).mp hw, hwv]
  have hcoreq4 : IsCoreOf q4 (canonicalFacts q4) := by
    refine ⟨subset_refl _, ?_, ⟨id, isHom_id _ _⟩, ⟨id, isHom_id _ _⟩⟩
    rw [hq4f, hq4a]; exact hcore
  have hv4 : (symmDiff C1 ((canonicalFacts q4).image (renameAtom ρ4))).card ∈
      editDistValues P.inst.query q4 := ⟨_, _, ρ4, hc1, hcoreq4, hρ4A, rfl⟩
  have hed4 : editDist P.inst.query q4 ≤
      (symmDiff C1 ((canonicalFacts q4).image (renameAtom ρ4))).card := Nat.sInf_le hv4
  have hSrep : (P.Srep r1 r2).card =
      (symmDiff C1 ((canonicalFacts q4).image (renameAtom ρ4))).card := by
    rw [P.card_Srep r1 r2 hnd1 hok hρ4 hRho.range, hq4f]
    change (symmDiff (P.side P.hq c1).facts _).card = _
    rw [hpk1]
  have hle : (P.Sstar r1).card ≤ (P.Srep r1 r2).card := by omega
  obtain ⟨F, hF⟩ := (exists_injRel_iff _ _).mpr hle
  exact ⟨⟨fun _ _ _ => False, fun _ _ => False, F⟩, hbase, hok1, hok2,
    Or.inr (Or.inr (Or.inr hF))⟩

theorem isYes_iff_psi (hP : P.Good) (hW : 2 ≤ Fintype.card W) :
    IsYes P.inst ↔ ∃ r1 : R1 W, ∀ r2 : R2 W, ∃ r3 : R3 W, P.Psi r1 r2 r3 :=
  ⟨P.psi_of_isYes hP, P.isYes_of_psi hP hW⟩

end PD

end Mem
