import Proof.AtmF

/-!
# The reduction from alternating machines to FC-Datalog, as a template
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity

abbrev C8 := Cond LT2 8
abbrev N8 := NumT LT2 8

/-! ### Conditions -/

noncomputable def cEqC (i j : Fin 8) : C8 := ⟨[i, j], tEq 0 1⟩
noncomputable def cNotEq (i j : Fin 8) : C8 := ⟨[i, j], ∼ (tEq 0 1)⟩
noncomputable def cFalse : C8 := ⟨[], ⊥⟩
noncomputable def cAcc : C8 := ⟨[0], tR1 atmAcc 0⟩
noncomputable def cEx : C8 := ⟨[0, 1, 2, 3, 4, 5], ∼ (blk1F 0) ⊓ succF 0 1 2 3 4 5⟩
noncomputable def cSucc : C8 := ⟨[0, 1, 2, 3, 4, 5], succF 0 1 2 3 4 5⟩
noncomputable def cUniv : C8 := ⟨[0, 1, 2], univF 0 1 2⟩
noncomputable def cStart : C8 := ⟨[0], startF 0⟩
noncomputable def cMin7 : C8 := ⟨[7], minPosF 0⟩
noncomputable def cInit : C8 := ⟨[6, 7], initF 0 1⟩
noncomputable def cTape (hc ac : Fin 8) : C8 :=
  ⟨[6, 7, hc, ac], (tEq 0 2 ⊓ tEq 1 3) ⊔ (∼ (tEq 0 2) ⊓ tEq 1 0)⟩

/-! ### Names -/

/-- The constant variable of the element in coordinate `i`. -/
noncomputable def cvT (i : Fin 8) : N8 := .bits cFalse 7 (cEqC 7 i)
/-- The tape variable of the cell in coordinate `6`. -/
noncomputable def xvT : N8 := .bits ctop 7 (cEqC 7 6)
/-- The argument for cell `6` of the tape whose head is at `hc` holding `ac`. -/
noncomputable def tapeT (hc ac : Fin 8) : N8 := .bits (cNotEq 6 hc) 7 (cTape hc ac)

/-! ### Atoms and rules -/

noncomputable def constsT : LT LT2 8 (AtomT LT2 8) :=
  .loop 6 ctop (.one (.eq (cvT 6) (.app (.loop 7 ctop (.one (.term (.zo (cEqC 7 6)))))
    (.one (.term .zero)))))

noncomputable def xsT : LT LT2 8 (AtomT LT2 8) := .loop 6 ctop (.one (.eq xvT (.one (.var xvT))))

noncomputable def hvAtomT : AtomT LT2 8 := .eq .one (.one (.var .one))

noncomputable def headAccT : LT LT2 8 N8 := .app (.one (cvT 0)) (.app (.one .one) (.loop 6 ctop (.one xvT)))

noncomputable def headStepT : LT LT2 8 N8 :=
  .app (.one (cvT 0)) (.app (.one (cvT 1)) (.loop 6 ctop (.one (tapeT 1 2))))

noncomputable def wAtomT : AtomT LT2 8 :=
  .rel .one (.app (.one (cvT 3)) (.app (.one (cvT 4)) (.loop 6 ctop (.one (tapeT 1 5)))))

noncomputable def wInitT : AtomT LT2 8 :=
  .rel .one (.app (.one (cvT 0)) (.app (.one (.bits cFalse 7 cMin7))
    (.loop 6 ctop (.one (.bits cFalse 7 cInit)))))

noncomputable def ruleAccT : RuleT LT2 8 := ⟨.one, headAccT, .app constsT (.app xsT (.one hvAtomT))⟩
noncomputable def ruleExT : RuleT LT2 8 := ⟨.one, headStepT, .app constsT (.one wAtomT)⟩
noncomputable def ruleUnivT : RuleT LT2 8 :=
  ⟨.one, headStepT, .app constsT (.loop 3 ctop (.loop 4 ctop (.loop 5 cSucc (.one wAtomT))))⟩
noncomputable def ruleAnsT : RuleT LT2 8 := ⟨.zero, .nil, .app constsT (.one wInitT)⟩

noncomputable def rulesT : LT LT2 8 (RuleT LT2 8) :=
  .app (.loop 0 cAcc (.one ruleAccT))
    (.app (.loop 0 ctop (.loop 1 ctop (.loop 2 ctop (.loop 3 ctop (.loop 4 ctop
      (.loop 5 cEx (.one ruleExT)))))))
      (.app (.loop 0 ctop (.loop 1 ctop (.loop 2 cUniv (.one ruleUnivT))))
        (.loop 0 cStart (.one ruleAnsT))))

noncomputable def relsT : LT LT2 8 (RelT LT2 8) :=
  .app (.one ⟨.zero, .nil⟩) (.one ⟨.one, .app (.one ()) (.app (.one ()) (.loop 6 ctop (.one ())))⟩)

noncomputable def wordT : LT LT2 8 N8 :=
  .app (.loop 6 ctop (.one .zero)) (.app (.one .one) (.loop 6 ctop (.one .zero)))

noncomputable def progT : ProgT LT2 8 := ⟨.zero, relsT, .zero, rulesT, wordT⟩

/-! ### Well-formedness of the layout -/

/-- A Boolean check of well-formedness. -/
def Lay.wfb {LB : FirstOrder.Language.{0, 0}} {D : ℕ} : Lay LB D → List (Fin D) → Bool
  | .leaf _, _ => true
  | .nil, _ => true
  | .cat a b, B => a.wfb B && b.wfb B
  | .loop i c b, B => !(B.contains i) && c.vars.all (fun v => v == i || B.contains v) &&
      b.wfb (i :: B)

theorem Lay.wf_of_wfb {LB : FirstOrder.Language.{0, 0}} {D : ℕ} (Ly : Lay LB D) (B : List (Fin D))
    (h : Ly.wfb B = true) : Ly.WF B.toFinset := by
  induction Ly generalizing B with
  | leaf s => trivial
  | nil => trivial
  | cat a b iha ihb =>
    simp only [Lay.wfb, Bool.and_eq_true] at h
    exact ⟨iha B h.1, ihb B h.2⟩
  | loop i c b ih =>
    simp only [Lay.wfb, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    simp only [List.contains_eq_any_beq, List.any_eq_false, List.any_eq_true, beq_iff_eq,
      exists_eq_right] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨by simpa using fun h => h1 i h rfl, fun v hv => ?_, ?_⟩
    · rcases h2 v hv with rfl | ⟨w, hw, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (by simpa using hw)
    · have := ih (i :: B) h3
      simpa [List.toFinset_cons] using this

theorem progT_wf : (progT.lay).WF (∅ : Finset (Fin 8)) := by
  have := Lay.wf_of_wfb progT.lay [] (by decide)
  simpa using this

end FCD
