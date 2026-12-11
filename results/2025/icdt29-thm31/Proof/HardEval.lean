import Proof.HardNames

/-!
# Evaluating the template of the reduction
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

section Sem

variable {A : Type} [LT2.Structure A] [LinearOrder A] [Fintype A]

local notation "M" => atmData 2 A

/-- One step of the machine, by its components. -/
def SuccR (q h a q' h' a' : A) : Prop :=
  ∃ τ, (M).Tr τ ∧ (M).Src τ q ∧ (M).Read τ a ∧ (M).Dst τ q' ∧ (M).Write τ a' ∧
    (((M).Right τ ∧ SuccPos (M).Le (M).Posn h h') ∨ (¬ (M).Right τ ∧ SuccPos (M).Le (M).Posn h' h))

theorem cEqC_eval (i j : Fin 8) (x : Fin 8 → A) : (cEqC i j).eval x ↔ x i = x j := by
  simp [cEqC, Cond.eval, Cond.formula, Formula.realize_relabel]

theorem cNotEq_eval (i j : Fin 8) (x : Fin 8 → A) : (cNotEq i j).eval x ↔ x i ≠ x j := by
  simp [cNotEq, Cond.eval, Cond.formula, Formula.realize_relabel]

theorem cFalse_eval (x : Fin 8 → A) : ¬ (cFalse : C8).eval x := by
  simp [cFalse, Cond.eval, Cond.formula]

theorem cAcc_eval (x : Fin 8 → A) : cAcc.eval x ↔ (M).Acc (x 0) := by
  simp only [cAcc, Cond.eval, Cond.formula, Formula.realize_relabel, realize_tR1]
  rfl

theorem cSucc_eval (x : Fin 8 → A) : cSucc.eval x ↔ SuccR (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp only [cSucc, Cond.eval, Cond.formula, Formula.realize_relabel, realize_succF]
  rfl

theorem cEx_eval (x : Fin 8 → A) :
    cEx.eval x ↔ ¬ (M).IsUniv true (x 0) ∧ SuccR (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp only [cEx, Cond.eval, Cond.formula, Formula.realize_relabel, Formula.realize_inf,
    Formula.realize_not, realize_succF, blk1F, realize_tR1, isUniv_iff]
  rfl

theorem cUniv_eval (x : Fin 8 → A) :
    cUniv.eval x ↔ (M).IsUniv true (x 0) ∧ ∃ q' h' a', SuccR (x 0) (x 1) (x 2) q' h' a' := by
  simp only [cUniv, Cond.eval, Cond.formula, Formula.realize_relabel, univF, isUniv_iff]
  fo_simp
  simp only [blk1F, realize_tR1, realize_succF]
  rfl

theorem cStart_eval (x : Fin 8 → A) :
    cStart.eval x ↔ (M).Start (x 0) ∧ (M).toTMData.WellFormed ∧ (M).BlocksSplit := by
  simp only [cStart, Cond.eval, Cond.formula, Formula.realize_relabel, startF]
  fo_simp
  rw [realize_wfF, realize_splitF]
  rfl

theorem cMin7_eval (x : Fin 8 → A) : cMin7.eval x ↔ MinPos (M).Le (M).Posn (x 7) := by
  simp only [cMin7, Cond.eval, Cond.formula, Formula.realize_relabel, minPosF]
  fo_simp
  rfl

theorem cInit_eval (x : Fin 8 → A) : cInit.eval x ↔ (M).InitTape (x 6) (x 7) := by
  simp only [cInit, Cond.eval, Cond.formula, Formula.realize_relabel, initF]
  fo_simp
  rfl

theorem cTape_eval (hc ac : Fin 8) (x : Fin 8 → A) :
    (cTape hc ac).eval x ↔ (x 6 = x hc ∧ x 7 = x ac) ∨ (x 6 ≠ x hc ∧ x 7 = x 6) := by
  simp [cTape, Cond.eval, Cond.formula, Formula.realize_relabel]

end Sem

end FCD

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

section Vals

variable {A : Type} [LT2.Structure A] [LinearOrder A] [Fintype A]

local notation "M" => atmData 2 A

open Classical in
theorem cvT_val (i : Fin 8) (hi : i ≠ 7) (x : Fin 8 → A) : (cvT i).val x = cvN (x i) := by
  simp only [cvT, NumT.val, cvN]
  congr 1
  simp only [List.cons.injEq, cFalse_eval, decide_false, true_and]
  apply List.map_congr_left
  intro d _
  simp only [cEqC_eval, Function.update_self, Function.update_of_ne hi]

open Classical in
theorem xvT_val (x : Fin 8 → A) : xvT.val x = xvN (x 6) := by
  simp only [xvT, NumT.val, xvN]
  congr 1
  simp only [List.cons.injEq, cond_ctop, decide_true, true_and]
  apply List.map_congr_left
  intro d _
  simp only [cEqC_eval, Function.update_self, Function.update_of_ne (show (6 : Fin 8) ≠ 7 by decide)]

open Classical in
theorem tapeT_val (hc ac : Fin 8) (h1 : hc ≠ 7) (h2 : ac ≠ 7) (x : Fin 8 → A) :
    (tapeT hc ac).val x = if x 6 = x hc then cvN (x ac) else xvN (x 6) := by
  simp only [tapeT, NumT.val, cvN, xvN]
  have h67 : (6 : Fin 8) ≠ 7 := by decide
  by_cases h : x 6 = x hc
  · rw [if_pos h]
    congr 1
    simp only [List.cons.injEq, cNotEq_eval, h, ne_eq, not_true_eq_false, decide_false, true_and]
    apply List.map_congr_left
    intro d _
    simp only [cTape_eval, Function.update_self, Function.update_of_ne h67,
      Function.update_of_ne h1, Function.update_of_ne h2, h, true_and, ne_eq, not_true_eq_false,
      false_and, or_false]
  · rw [if_neg h]
    congr 1
    simp only [List.cons.injEq, cNotEq_eval, h, ne_eq, not_false_eq_true, decide_true, true_and]
    apply List.map_congr_left
    intro d _
    simp only [cTape_eval, Function.update_self, Function.update_of_ne h67,
      Function.update_of_ne h1, h, false_and, ne_eq, not_false_eq_true, true_and, false_or]

/-- The name standing for the lowest position. -/
noncomputable def mnN (A : Type) [LT2.Structure A] [LinearOrder A] [Fintype A] : ℕ :=
  open Classical in numVal (false :: (els A).map fun d => decide (MinPos (atmData 2 A).Le (atmData 2 A).Posn d))

/-- The name standing for the initial content of the cell `p`. -/
noncomputable def inN (p : A) : ℕ :=
  open Classical in numVal (false :: (els A).map fun d => decide ((atmData 2 A).InitTape p d))

open Classical in
theorem minT_val (x : Fin 8 → A) : (NumT.bits cFalse 7 cMin7 : N8).val x = mnN A := by
  simp only [NumT.val, mnN]
  congr 1
  simp only [List.cons.injEq, cFalse_eval, decide_false, true_and]
  apply List.map_congr_left
  intro d _
  simp only [cMin7_eval, Function.update_self]

open Classical in
theorem initT_val (x : Fin 8 → A) : (NumT.bits cFalse 7 cInit : N8).val x = inN (x 6) := by
  simp only [NumT.val, inN]
  congr 1
  simp only [List.cons.injEq, cFalse_eval, decide_false, true_and]
  apply List.map_congr_left
  intro d _
  simp only [cInit_eval, Function.update_self,
    Function.update_of_ne (show (6 : Fin 8) ≠ 7 by decide)]

open Classical in
theorem loop_one_eval {α β : Type} (i : Fin 8) (c : C8) (t : α) (f : α → (Fin 8 → A) → β)
    (x : Fin 8 → A) : (LT.loop i c (LT.one t)).eval f x =
      ((els A).filter fun a => decide (c.eval (Function.update x i a))).map
        fun a => f t (Function.update x i a) := by
  simp only [LT.eval]
  rw [← List.map_eq_flatMap]

theorem loop_ctop_one_eval {α β : Type} (i : Fin 8) (t : α) (f : α → (Fin 8 → A) → β)
    (x : Fin 8 → A) : (LT.loop i (ctop : C8) (LT.one t)).eval f x =
      (els A).map fun a => f t (Function.update x i a) := by
  rw [loop_one_eval]
  simp [cond_ctop]

/-- The atoms fixing the constant variables. -/
noncomputable def constsE (A : Type) [LinearOrder A] [Fintype A] : List Atom :=
  (els A).map fun b => Atom.eq (cvN b)
    (((els A).map fun d => PSym.term (if d = b then 1 else 0)) ++ [PSym.term 0])

/-- The atoms mentioning the tape variables. -/
noncomputable def xsE (A : Type) [LinearOrder A] [Fintype A] : List Atom :=
  (els A).map fun a => Atom.eq (xvN a) [PSym.var (xvN a)]

/-- The argument of cell `p` of a tape with head `h` holding `a` there. -/
noncomputable def tapeN (h a p : A) : ℕ := if p = h then cvN a else xvN p

noncomputable def headStepE (q h a : A) : List Var := cvN q :: cvN h :: (els A).map (tapeN h a)

noncomputable def wAtomE (q' h' h a' : A) : Atom :=
  .rel 1 (cvN q' :: cvN h' :: (els A).map (tapeN h a'))

theorem constsT_eval (x : Fin 8 → A) : constsT.eval AtomT.eval x = constsE A := by
  simp only [constsT, loop_ctop_one_eval, constsE, AtomT.eval]
  apply List.map_congr_left
  intro b _
  rw [cvT_val 6 (by decide), Function.update_self]
  congr 1
  simp only [LT.eval, PSymT.eval, NumT.val]
  rw [← List.map_eq_flatMap]
  simp only [cond_ctop, decide_true, List.filter_true]
  congr 1
  apply List.map_congr_left
  intro d _
  simp [cEqC_eval]

theorem xsT_eval (x : Fin 8 → A) : xsT.eval AtomT.eval x = xsE A := by
  simp only [xsT, loop_ctop_one_eval, xsE, AtomT.eval, LT.eval, PSymT.eval, xvT_val,
    Function.update_self]

end Vals

end FCD

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

section Rules

variable {A : Type} [LT2.Structure A] [LinearOrder A] [Fintype A]

local notation "M" => atmData 2 A

open Classical in
theorem flat_ctop {β : Type} (g : A → β) (x : Fin 8 → A) (i : Fin 8) :
    ((els A).filter fun a => decide ((ctop : C8).eval (Function.update x i a))).flatMap
      (fun a => [g a]) = (els A).map g := by
  rw [← List.map_eq_flatMap]
  simp [cond_ctop]

theorem mem_eval_loop {α β : Type} (i : Fin 8) (c : C8) (l : LT LT2 8 α) (f : α → (Fin 8 → A) → β)
    (x : Fin 8 → A) (b : β) :
    b ∈ (LT.loop i c l).eval f x ↔ ∃ a, c.eval (Function.update x i a) ∧
      b ∈ l.eval f (Function.update x i a) := by
  simp only [LT.eval, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨-, hc⟩, hb⟩; exact ⟨a, hc, hb⟩
  · rintro ⟨a, hc, hb⟩; exact ⟨a, ⟨mem_els a, hc⟩, hb⟩

theorem mem_eval_one {α β : Type} (t : α) (f : α → (Fin 8 → A) → β) (x : Fin 8 → A) (b : β) :
    b ∈ (LT.one t : LT LT2 8 α).eval f x ↔ b = f t x := by
  simp [LT.eval]

theorem mem_eval_app {α β : Type} (l1 l2 : LT LT2 8 α) (f : α → (Fin 8 → A) → β)
    (x : Fin 8 → A) (b : β) : b ∈ (LT.app l1 l2).eval f x ↔ b ∈ l1.eval f x ∨ b ∈ l2.eval f x := by
  simp [LT.eval]

theorem headStepT_eval (x : Fin 8 → A) :
    headStepT.eval NumT.val x = headStepE (x 0) (x 1) (x 2) := by
  simp only [headStepT, LT.eval, flat_ctop, headStepE, List.singleton_append,
    List.cons.injEq]
  refine ⟨cvT_val 0 (by decide) x, cvT_val 1 (by decide) x, ?_⟩
  apply List.map_congr_left
  intro p _
  rw [tapeT_val 1 2 (by decide) (by decide)]
  simp [tapeN, Function.update_apply]

theorem headAccT_eval (x : Fin 8 → A) :
    headAccT.eval NumT.val x = cvN (x 0) :: 1 :: (els A).map xvN := by
  simp only [headAccT, LT.eval, flat_ctop, List.singleton_append, List.cons.injEq]
  refine ⟨cvT_val 0 (by decide) x, rfl, ?_⟩
  apply List.map_congr_left
  intro p _
  rw [xvT_val, Function.update_self]

theorem wAtomT_eval (x : Fin 8 → A) : wAtomT.eval x = wAtomE (x 3) (x 4) (x 1) (x 5) := by
  simp only [wAtomT, AtomT.eval, LT.eval, flat_ctop, wAtomE, List.singleton_append,
    Atom.rel.injEq, List.cons.injEq]
  refine ⟨rfl, cvT_val 3 (by decide) x, cvT_val 4 (by decide) x, ?_⟩
  apply List.map_congr_left
  intro p _
  rw [tapeT_val 1 5 (by decide) (by decide)]
  simp [tapeN, Function.update_apply]

/-- The atom of the start rule. -/
noncomputable def wInitE (q0 : A) : Atom := .rel 1 (cvN q0 :: mnN A :: (els A).map inN)

theorem wInitT_eval (x : Fin 8 → A) : wInitT.eval x = wInitE (x 0) := by
  simp only [wInitT, AtomT.eval, LT.eval, flat_ctop, wInitE, List.singleton_append,
    Atom.rel.injEq, List.cons.injEq]
  refine ⟨rfl, cvT_val 0 (by decide) x, minT_val x, ?_⟩
  apply List.map_congr_left
  intro p _
  rw [initT_val, Function.update_self]

/-- The atom `Ans` is derived from. -/
def hvE : Atom := .eq 1 [.var 1]

theorem ruleAccT_eval (x : Fin 8 → A) :
    ruleAccT.eval x = ⟨1, cvN (x 0) :: 1 :: (els A).map xvN, constsE A ++ (xsE A ++ [hvE])⟩ := by
  simp only [ruleAccT, RuleT.eval, NumT.val, headAccT_eval, LT.eval, constsT_eval, xsT_eval]
  rfl

theorem ruleExT_eval (x : Fin 8 → A) :
    ruleExT.eval x = ⟨1, headStepE (x 0) (x 1) (x 2),
      constsE A ++ [wAtomE (x 3) (x 4) (x 1) (x 5)]⟩ := by
  simp only [ruleExT, RuleT.eval, NumT.val, headStepT_eval, LT.eval, constsT_eval, wAtomT_eval]

theorem ruleAnsT_eval (x : Fin 8 → A) :
    ruleAnsT.eval x = ⟨0, [], constsE A ++ [wInitE (x 0)]⟩ := by
  simp only [ruleAnsT, RuleT.eval, NumT.val, LT.eval, constsT_eval, wInitT_eval]

theorem ruleUnivT_eval (x : Fin 8 → A) :
    (ruleUnivT.eval x).head = 1 ∧ (ruleUnivT.eval x).headArgs = headStepE (x 0) (x 1) (x 2) ∧
      ∀ φ, φ ∈ (ruleUnivT.eval x).body ↔ φ ∈ constsE A ∨
        ∃ q' h' a', SuccR (x 0) (x 1) (x 2) q' h' a' ∧ φ = wAtomE q' h' (x 1) a' := by
  refine ⟨rfl, headStepT_eval x, fun φ => ?_⟩
  show φ ∈ (LT.app constsT (LT.loop 3 ctop (LT.loop 4 ctop (LT.loop 5 cSucc
    (LT.one wAtomT))))).eval AtomT.eval x ↔ _
  rw [mem_eval_app, constsT_eval]
  apply or_congr Iff.rfl
  simp only [mem_eval_loop, mem_eval_one, cond_ctop, true_and, cSucc_eval, wAtomT_eval,
    Function.update_apply]
  simp

end Rules

end FCD
