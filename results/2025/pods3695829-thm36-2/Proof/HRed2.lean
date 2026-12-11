import Proof.HRed

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

theorem hdb_edb0 {g : GFact (Cst A)} (hg : HDb g) : g.pred ∈ edbPreds qH := by
  rw [edb_eq]; cases hg <;> simp

theorem sdb_iff [Finite A] (m : A) (hm : ∀ y, m ≤ y) (a : GFact (Out A)) :
    (sInst qH (Out A)).db a ↔ ∃ g, HDb g ∧ g.map (fC m hm) = a := by
  constructor
  · rintro ⟨hp, h⟩
    rw [db_iff] at h
    refine ⟨⟨a.pred, a.args.map gC⟩, h.2, ?_⟩
    obtain ⟨p, l⟩ := a
    simp only [GFact.map, List.map_map, GFact.mk.injEq, true_and]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun e he => fC_gC m hm (h.1 e he)
  · rintro ⟨g, hg, rfl⟩
    exact ⟨hdb_edb0 hg, db_fC m hm hg (hdb_edb0 hg)⟩

theorem sbag_iff [Finite A] (m : A) (hm : ∀ y, m ≤ y) (a : GFact (Out A)) :
    (sInst qH (Out A)).inBag a ↔ ∃ g, HDb g ∧ g.map (fC m hm) = a :=
  sdb_iff m hm a

theorem sdb_nonpos {a : GFact (Out A)} (h : (sInst qH (Out A)).db a) : ∀ e ∈ a.args, NonPos e := by
  obtain ⟨hp, h⟩ := h
  rw [db_iff] at h
  exact h.1

theorem sdb_map {a : GFact (Out A)} (h : (sInst qH (Out A)).db a) : HDb (a.map gC) := by
  obtain ⟨hp, h⟩ := h
  rw [db_iff] at h
  exact h.2

theorem yes_out_iff [Finite A] (hwf : QsatWf A) (m : A) (hm : ∀ y, m ≤ y) :
    (sInst qH (Out A)).Yes qH ↔ (absInst A).Yes qH := by
  constructor
  · refine Inst.Yes.map gC ?_ ?_ ?_ ?_ ?_
    · rintro c d ⟨f, hf, hc⟩ ⟨f', hf', hd⟩ he
      rw [← fC_gC m hm (sdb_nonpos hf c hc), ← fC_gC m hm (sdb_nonpos hf' d hd), he]
    · intro a h; exact sdb_map h
    · intro t ht
      obtain ⟨x0, rfl, h0⟩ := (ans_iff t).mp ht
      simp only [absInst, List.map_cons, List.map_nil]
      rw [(gC_s (nonPos_of (by simp [h0]))).mpr h0]
    · intro b
      simp only [absInst]
      constructor
      · intro hb
        refine ⟨b.map (fC m hm), (sbag_iff m hm _).mpr ⟨b, hb, rfl⟩, ?_⟩
        obtain ⟨p, l⟩ := b
        simp only [GFact.map, List.map_map, GFact.mk.injEq, true_and]
        conv_rhs => rw [← List.map_id l]
        exact List.map_congr_left fun a _ => gC_fC m hm a
      · rintro ⟨a, ha, rfl⟩
        exact sdb_map ha
    · intro a ha
      obtain ⟨g, hg, rfl⟩ := (sbag_iff m hm a).mp ha
      have : (g.map (fC m hm)).map gC = g := by
        obtain ⟨p, l⟩ := g
        simp only [GFact.map, List.map_map, GFact.mk.injEq, true_and]
        conv_rhs => rw [← List.map_id l]
        exact List.map_congr_left fun a _ => gC_fC m hm a
      simp only [absInst]
      rw [this, mult_fC hwf m hm hg]
  · refine Inst.Yes.map (fC m hm) ?_ ?_ ?_ ?_ ?_
    · intro c d _ _ h; exact fC_inj m hm h
    · intro a ha; exact (sdb_iff m hm _).mpr ⟨a, ha, rfl⟩
    · intro t ht
      simp only [absInst] at ht
      subst ht
      exact (ans_iff _).mpr ⟨fC m hm .s, rfl, rfl⟩
    · intro b
      rw [sbag_iff m hm]
      rfl
    · intro a ha
      exact mult_fC hwf m hm ha

theorem exists_min [Finite A] [Nonempty A] : ∃ m : A, ∀ y, m ≤ y := by
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  exact ⟨m, hm⟩

/-- **The reduction from QSAT.** -/
noncomputable def hardReduction : QSAT ≤ʳᶠᵒ[≤] (wellFormed qH ⊓ problem qH) where
  Tag := HTag
  dim := 2
  toRelInterpretation := hInterp
  dom_nonempty A _ _ _ _ := by
    obtain ⟨m, hm⟩ := exists_min (A := A)
    exact ⟨.s, ![m, m], (realize_hDom .s ![m, m]).mpr ⟨rfl, hm⟩⟩
  correct A _ _ _ _ := by
    obtain ⟨m, hm⟩ := exists_min (A := A)
    change QsatHolds A ↔ (wellFormed qH ⊓ problem qH) (Out A)
    rw [DecisionProblem.min_holds]
    change QsatHolds A ↔ (Out A) ⊨ wfSentence qH ∧ (sInst qH (Out A)).Yes qH
    rw [realize_wfSentence]
    constructor
    · rintro ⟨hwf, hw⟩
      exact ⟨wf_out hwf m hm, (yes_out_iff hwf m hm).mpr ((abs_correct hwf).mp hw)⟩
    · rintro ⟨hW, hY⟩
      have hwf : QsatWf A := by
        by_contra hn
        apply hW.noJunk (fC m hm .s)
        unfold IsJunk
        rw [RelFOInterpretation.relMap_mapRel]
        simp only [hInterp, rJunk, hRel, Formula.realize_not, realize_wfF]
        exact hn
      exact ⟨hwf, (abs_correct hwf).mpr ((yes_out_iff hwf m hm).mp hY)⟩

/-- **PSPACE-hardness.** -/
theorem hard : PSPACE.Hard (wellFormed qH ⊓ problem qH) :=
  PSPACE.hard_of_relOrderedReduction hardReduction qsat_PSPACE_complete.hard

end Hard
