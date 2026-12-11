import Proof.Mem.PsiLemmas

/-!
# From the semantic statement to yes-instances
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Mem

open Problem

variable {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

namespace PD

variable (P : PD W)

theorem getElem_of_map_eq {f : ℕ → ℕ} {l l' : List ℕ} (h : l.map f = l') (i : ℕ)
    (hi : i < l.length) : f l[i] = l'[i]'(by rw [← h]; simpa using hi) := by
  subst h; simp

/-- A second block with nothing in it. -/
def r2₀ : R2 W := ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False,
  ⟨fun _ _ => False, fun _ _ _ => False, fun _ _ => False, fun _ _ => False⟩,
  fun _ _ => False, fun _ _ _ => False, fun _ _ => False⟩

theorem editDistValues_nonempty (q p : CQ) (hq : q.answer.Nodup) (hp : p.answer.Nodup)
    (hlen : p.answer.length = q.answer.length) : (editDistValues q p).Nonempty := by
  obtain ⟨C1, h1⟩ := exists_core q
  obtain ⟨C2, h2⟩ := exists_core p
  obtain ⟨ρ, hρ⟩ := exists_perm_map hp hq hlen
  exact ⟨_, C1, C2, ρ, h1, h2, hρ, rfl⟩

theorem isYes_of_psi (hP : P.Good) (hW : 2 ≤ Fintype.card W)
    (h : ∃ r1 : R1 W, ∀ r2 : R2 W, ∃ r3 : R3 W, P.Psi r1 r2 r3) : IsYes P.inst := by
  classical
  obtain ⟨r1, hall⟩ := h
  obtain ⟨-, ⟨hwf, hcL⟩, ⟨hn1, hn2, hh1, hh2, hhp, hhc, hrs, hrsA⟩, -, -⟩ := hall (r2₀ (W := W))
  -- the two cores
  have hcore1 : IsCoreOf P.inst.query (P.side P.hq r1.c1).facts := by
    rw [show P.inst.query = P.cqOf P.hq from rfl, isCoreOf_side_iff]
    refine ⟨fun H hH => ?_, r1.h1, hh1⟩
    obtain ⟨_, hpsi⟩ := hall { r2₀ with e1 := H }
    exact hpsi.2.2.1.1 hH
  have hcore2 : IsCoreOf P.inst.candidate (P.side P.hc r1.c2).facts := by
    rw [show P.inst.candidate = P.cqOf P.hc from rfl, isCoreOf_side_iff]
    refine ⟨fun H hH => ?_, r1.h2, hh2⟩
    obtain ⟨_, hpsi⟩ := hall { r2₀ with e2 := H }
    exact hpsi.2.2.1.2.1 hH
  -- the candidate fits and generalizes
  have hfit : Fits P.inst.candidate P.inst.pos P.inst.neg := by
    rw [P.fits_iff P.SC P.sc_facts.symm rfl]
    refine ⟨fun e he => ⟨_, hhp e he⟩, fun e he H hH => ?_⟩
    obtain ⟨_, hpsi⟩ := hall { r2₀ with hn := fun _ => H }
    exact hpsi.2.2.1.2.2 e he hH
  have hcont : Contained P.inst.query P.inst.candidate :=
    (P.contained_iff' P.SC P.sc_facts.symm rfl).mpr ⟨_, hhc⟩
  -- the renaming of the candidate
  obtain ⟨ρs, hρs⟩ := exists_compat hrs (Finset.univ.image P.val) (fun s _ => by simp)
  have hρsA : P.inst.candidate.answer.map ρs = P.inst.query.answer := by
    show ((P.tl P.hc).map P.val).map ρs = (P.tl P.hq).map P.val
    apply List.ext_getElem (by simp [hrsA.1])
    intro i h1 h2
    simp only [List.length_map] at h1 h2
    obtain ⟨w, hw, hwv⟩ := hrsA.2 i h1 h2
    simp only [List.getElem_map]
    rw [(hρs _ _ trivial (hrs.range _ _ hw).2).mp hw, hwv]
  set vs := (symmDiff (P.side P.hq r1.c1).facts
    ((P.side P.hc r1.c2).facts.image (renameAtom ρs))).card with hvs
  have hvsmem : vs ∈ editDistValues P.inst.query P.inst.candidate :=
    ⟨_, _, ρs, hcore1, hcore2, hρsA, rfl⟩
  have hed : editDist P.inst.query P.inst.candidate ≤ vs := Nat.sInf_le hvsmem
  have hSstar : (P.Sstar r1).card = vs := P.card_Sstar r1 hn1 hn2 hρs hrs.range
  -- the minimality
  refine ⟨hwf, hcL, ⟨hfit, hcont⟩, ?_⟩
  rintro ⟨p, hpL, ⟨hpfit, hpcont⟩, hlt⟩
  have hlt' : editDist P.inst.query p < editDist P.inst.query P.inst.candidate := by
    unfold ProxLt ProxLe at hlt; omega
  have hqnd : P.inst.query.answer.Nodup := hwf.1.2.1
  have hpnd : p.answer.Nodup := hpL.2.1
  have hplen : p.answer.length = P.inst.query.answer.length := hpL.1
  obtain ⟨C1', C2, ρ'', hc1', hc2, hans'', hval⟩ :=
    Nat.sInf_mem (editDistValues_nonempty _ _ hqnd hpnd hplen)
  obtain ⟨σ1, hσ1a, hσ1⟩ := core_unique (P.query_safe hwf) hcore1 hc1'
  let ρ3 : Equiv.Perm ℕ := ρ''.trans σ1.symm
  have hcard3 : (symmDiff (P.side P.hq r1.c1).facts (C2.image (renameAtom ρ3))).card =
      editDist P.inst.query p := by
    rw [← card_symmDiff_image_perm σ1, ← hσ1]
    have : (C2.image (renameAtom ρ3)).image (renameAtom σ1) = C2.image (renameAtom ρ'') := by
      rw [Finset.image_image]
      congr 1
      funext β
      simp only [Function.comp_apply, ρ3]
      rw [← renameAtom_comp]
      congr 1
      funext v
      simp
    rw [this]
    exact hval
  -- the core query
  obtain ⟨hcf3, hans3⟩ := core_query_props hc2
  set p3 : CQ := ⟨p.answer, C2.toList⟩ with hp3
  have hsafe2 := answer_mem_adom_core hpL.2.2.1 hc2
  have hp3core : IsCoreExample (canonicalFacts p3) p3.answer := by rw [hcf3]; exact hc2.2.1
  have hp3fit : Fits p3 P.inst.pos P.inst.neg := by
    unfold Fits; simp only [← hans3]; exact hpfit
  -- the size bound
  have hcardC2 : C2.card ≤ Fintype.card (W × W) := by
    have h1 : C2.card = (C2.image (renameAtom ρ3)).card :=
      (Finset.card_image_of_injective _ (renameAtom_injective ρ3.injective)).symm
    have h2 : (C2.image (renameAtom ρ3)).card ≤ (P.side P.hq r1.c1).facts.card +
        (symmDiff (P.side P.hq r1.c1).facts (C2.image (renameAtom ρ3))).card := by
      rw [card_symmDiff_eq]
      have := Finset.card_le_card_sdiff_add_card (s := C2.image (renameAtom ρ3))
        (t := (P.side P.hq r1.c1).facts)
      omega
    have h3 : (P.side P.hq r1.c1).facts.card ≤ (P.al P.hq).length := by
      rw [P.side_facts_image]
      exact Finset.card_image_le.trans (P.card_ids_le _ _)
    have h4 : vs ≤ (P.al P.hq).length + (P.al P.hc).length := by
      rw [← hSstar, Sstar, card_tagged]
      have := P.card_ids_le P.hq r1.c1
      have := P.card_ids_le P.hc r1.c2
      have := Finset.card_filter_le (P.side P.hq r1.c1).ids
        (fun t => ¬ ∃ a ∈ (P.side P.hc r1.c2).ids, Hit P (P.side P.hc r1.c2) r1.rs a t)
      have := Finset.card_filter_le (P.side P.hc r1.c2).ids
        (fun a => ¬ ∃ t ∈ (P.side P.hq r1.c1).ids, Hit P (P.side P.hc r1.c2) r1.rs a t)
      omega
    have h5 := P.card_al_le hP
    rw [Fintype.card_prod]
    have : 2 * Fintype.card W ≤ Fintype.card W * Fintype.card W := Nat.mul_le_mul_right _ hW
    omega
  -- a representation of the core query
  obtain ⟨rep, σ, hok, hfacts, htuple⟩ := Rep.exists_rep P hP p3
    (by rw [hplen]; simp [PD.inst, PD.cqOf]) hpnd (by rw [hcf3]; exact hsafe2)
    (by
      intro α hα
      rw [hcf3] at hα
      have hαp : α ∈ p.body := mem_canonicalFacts.mp (hc2.1 hα)
      have := hpL.2.2.2 α hαp
      exact (P.mem_schema).mp this)
    (by rw [hcf3]; exact hcardC2)
  set q4 := Rep.cq P rep with hq4
  have hequi : Equi q4 (renameCQ σ p3) := by
    refine ⟨htuple, ?_⟩
    rw [Rep.cf_cq, hfacts, cf_renameCQ]
  have hq4ans : ∀ I a, Answers q4 I a ↔ Answers p I a := by
    intro I a
    rw [answers_equi hequi, answers_renameCQ, ← hans3]
  -- the renaming of the representation
  let ρ4 : Equiv.Perm ℕ := σ.symm.trans ρ3
  let Rho : Occ W → W → Prop := fun o w => Rep.OccOK P rep o ∧ P.QArg w ∧ ρ4 (Rep.rvar P rep o) = P.val w
  have hRho : RenRel (Rep.rvar P rep) (Rep.OccOK P rep) P.val P.QArg Rho := renRel_of_compat ρ4
  have hRhoC : Compat (Rep.rvar P rep) (Rep.OccOK P rep) P.val P.QArg Rho ρ4 := compat_of_def ρ4
  have hRhoA : P.RhoAns rep Rho := by
    intro t ht o ho
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    have hok_o := hok.ans_ok _ ht o ho
    obtain ⟨hoa, hoa'⟩ := Rep.ansOcc_spec P rep hok ht
    have hrv : Rep.rvar P rep o = Rep.rvar P rep (Rep.ansOcc P rep (P.tl P.hq)[i]) :=
      (Rep.rvar_eq_iff P rep hok hok_o hoa).mpr (hok.ans_fun _ ht _ _ ho hoa')
    have hplen' : p.answer.length = (P.tl P.hq).length := by
      rw [hplen]; simp [PD.inst, PD.cqOf]
    have htup : Rep.rvar P rep (Rep.ansOcc P rep (P.tl P.hq)[i]) =
        σ (p.answer[i]'(by omega)) := by
      have := getElem_of_map_eq htuple.symm i (by show i < p.answer.length; omega)
      simpa [Side.tuple, Rep.side] using this.symm
    have h1 : ρ'' (p.answer[i]'(by omega)) = P.val (P.tl P.hq)[i] := by
      have hans2 : p.answer.map ρ'' = (P.tl P.hq).map P.val := hans''
      have := getElem_of_map_eq hans2 i (by omega)
      simpa using this
    have h2 : σ1 (P.val (P.tl P.hq)[i]) = P.val (P.tl P.hq)[i] := by
      have hσ2 : ((P.tl P.hq).map P.val).map σ1 = (P.tl P.hq).map P.val := hσ1a
      have := getElem_of_map_eq hσ2 i (by simpa using hi)
      simpa using this
    have hval4 : ρ4 (Rep.rvar P rep o) = P.val (P.tl P.hq)[i] := by
      rw [hrv, htup]
      simp only [ρ4, ρ3, Equiv.coe_trans, Function.comp_apply, Equiv.symm_apply_apply]
      rw [h1, Equiv.symm_apply_eq, h2]
    obtain ⟨w, hw, hwv⟩ := P.qarg_of_answer hwf ht
    exact ⟨w, ⟨hok_o, hw, by rw [hval4, hwv]⟩, hwv⟩
  -- homomorphisms of the representation into the positive examples and the query
  have hq4f : canonicalFacts q4 = (Rep.side P rep).facts := Rep.cf_cq P rep
  have hq4a : q4.answer = (Rep.side P rep).tuple := rfl
  have hposH : ∀ e ∈ P.pos, ∃ H, HomRel (Rep.side P rep) (P.SE e) H := by
    intro e he
    have := (P.fits_iff (Rep.side P rep) hq4f hq4a).mp (by
      unfold Fits; simp only [hq4ans]; exact hpfit) |>.1
    exact this e he
  have hcH : ∃ H, HomRel (Rep.side P rep) P.SQ H := by
    rw [← P.contained_iff' _ hq4f hq4a, contained_iff, hq4ans, ← contained_iff]
    exact hpcont
  choose Hpf hHpf using hposH
  obtain ⟨Hc, hHc⟩ := hcH
  let Hp' : W → Occ W → W → Prop := fun e => if he : e ∈ P.pos then Hpf e he else fun _ _ => False
  let r2 : R2 W := ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False, rep, Rho, Hp', Hc⟩
  obtain ⟨r3, -, -, -, hesc⟩ := hall r2
  rcases hesc with hesc | hwit
  · exfalso
    rcases hesc with h | ⟨e, he, h⟩ | h | h | h
    · exact h hok
    · apply h; show HomRel _ _ (Hp' e)
      simp only [Hp', dif_pos he]; exact hHpf e he
    · exact h hHc
    · exact h hRho
    · exact h hRhoA
  · rcases hwit with ⟨e, he, hH⟩ | ⟨hN, hns⟩ | hF
    · have := (P.fits_iff (Rep.side P rep) hq4f hq4a).mp (by
        unfold Fits; simp only [hq4ans]; exact hpfit) |>.2
      exact this e he _ hH
    · apply hns
      have hc4 : IsCoreExample (Rep.side P rep).facts (Rep.side P rep).tuple := by
        rw [hfacts, htuple]
        exact isCoreExample_perm σ hp3core
      exact (isCoreExample_iff _).mp hc4 _ hN
    · have hle := (exists_injRel_iff (P.Sstar r1) (P.Srep r1 r2)).mp ⟨_, hF⟩
      rw [hSstar, P.card_Srep r1 r2 hn1 hok hRhoC hRho.range] at hle
      have : (Rep.side P rep).facts.image (renameAtom ρ4) = C2.image (renameAtom ρ3) := by
        rw [hfacts, Finset.image_image]
        congr 1
        funext β
        simp only [Function.comp_apply, ρ4]
        rw [← renameAtom_comp]
        congr 1
        funext v
        simp
      change vs ≤ (symmDiff (P.side P.hq r1.c1).facts
        ((Rep.side P rep).facts.image (renameAtom ρ4))).card at hle
      rw [this, hcard3] at hle
      omega

end PD

end Mem
