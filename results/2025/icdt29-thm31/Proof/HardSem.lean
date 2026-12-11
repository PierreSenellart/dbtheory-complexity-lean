import Proof.HardEval

/-!
# Correctness of the reduction
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

section Shape

variable {A : Type} [LT2.Structure A] [LinearOrder A] [Fintype A]

local notation "M" => atmData 2 A

/-- The instance built from a machine. -/
noncomputable def hInst (A : Type) [LT2.Structure A] [LinearOrder A] [Fintype A] [Nonempty A] :
    Instance := progT.eval (x0 A 8)

theorem eval_univ (x : Fin 8 → A) : (progT.eval x).program.univ = 0 := rfl
theorem eval_ans (x : Fin 8 → A) : (progT.eval x).program.ans = 0 := rfl

theorem eval_rels (x : Fin 8 → A) :
    (progT.eval x).program.rels = [(0, 0), (1, (els A).length + 2)] := by
  simp only [ProgT.eval, progT, relsT, LT.eval, RelT.eval, NumT.val, List.singleton_append,
    List.cons_append, List.nil_append, flat_ctop]
  simp

theorem eval_word (x : Fin 8 → A) : (progT.eval x).word = wW A := by
  simp only [ProgT.eval, progT, wordT, LT.eval, NumT.val, flat_ctop, wW]
  simp [List.map_const']

/-- The coordinates of a rule of the third family. -/
noncomputable def ux (x : Fin 8 → A) (q h a : A) : Fin 8 → A :=
  Function.update (Function.update (Function.update x 0 q) 1 h) 2 a

theorem univ_props (x : Fin 8 → A) (q h a : A) :
    (ruleUnivT.eval (ux x q h a)).head = 1 ∧ (ruleUnivT.eval (ux x q h a)).headArgs = headStepE q h a ∧
      ∀ φ, φ ∈ (ruleUnivT.eval (ux x q h a)).body ↔ φ ∈ constsE A ∨
        ∃ q' h' a', SuccR q h a q' h' a' ∧ φ = wAtomE q' h' h a' := by
  obtain ⟨h1, h2, h3⟩ := ruleUnivT_eval (ux x q h a)
  have e0 : ux x q h a 0 = q := by simp [ux, Function.update_apply]
  have e1 : ux x q h a 1 = h := by simp [ux, Function.update_apply]
  have e2 : ux x q h a 2 = a := by simp [ux, Function.update_apply]
  rw [e0, e1, e2] at h2 h3
  exact ⟨h1, h2, h3⟩

theorem mem_rules (x : Fin 8 → A) (ρ : Rule) : ρ ∈ (progT.eval x).program.rules ↔
    (∃ q, (M).Acc q ∧ ρ = ⟨1, cvN q :: 1 :: (els A).map xvN, constsE A ++ (xsE A ++ [hvE])⟩) ∨
    (∃ q h a q' h' a', ¬ (M).IsUniv true q ∧ SuccR q h a q' h' a' ∧
      ρ = ⟨1, headStepE q h a, constsE A ++ [wAtomE q' h' h a']⟩) ∨
    (∃ q h a, ((M).IsUniv true q ∧ ∃ q' h' a', SuccR q h a q' h' a') ∧
      ρ = ruleUnivT.eval (ux x q h a)) ∨
    (∃ q0, ((M).Start q0 ∧ (M).toTMData.WellFormed ∧ (M).BlocksSplit) ∧
      ρ = ⟨0, [], constsE A ++ [wInitE q0]⟩) := by
  show ρ ∈ rulesT.eval RuleT.eval x ↔ _
  simp only [rulesT, mem_eval_app, mem_eval_loop, mem_eval_one, cond_ctop, true_and, cAcc_eval,
    cEx_eval, cUniv_eval, cStart_eval, ruleAccT_eval, ruleExT_eval, ruleAnsT_eval, ux]
  apply or_congr
  · simp
  apply or_congr
  · simp only [Function.update_apply]
    simp only [show (1 : Fin 8) ≠ 0 by decide, show (2 : Fin 8) ≠ 0 by decide,
      show (3 : Fin 8) ≠ 0 by decide, show (4 : Fin 8) ≠ 0 by decide,
      show (5 : Fin 8) ≠ 0 by decide, show (2 : Fin 8) ≠ 1 by decide,
      show (3 : Fin 8) ≠ 1 by decide, show (4 : Fin 8) ≠ 1 by decide,
      show (5 : Fin 8) ≠ 1 by decide, show (3 : Fin 8) ≠ 2 by decide,
      show (4 : Fin 8) ≠ 2 by decide, show (5 : Fin 8) ≠ 2 by decide,
      show (4 : Fin 8) ≠ 3 by decide, show (5 : Fin 8) ≠ 3 by decide,
      show (5 : Fin 8) ≠ 4 by decide, if_true, if_false]
    constructor
    · rintro ⟨q, h, a, q', h', a', ⟨h1, h2⟩, rfl⟩; exact ⟨q, h, a, q', h', a', h1, h2, rfl⟩
    · rintro ⟨q, h, a, q', h', a', h1, h2, rfl⟩; exact ⟨q, h, a, q', h', a', ⟨h1, h2⟩, rfl⟩
  apply or_congr
  · simp only [Function.update_apply]
    simp only [show (0 : Fin 8) ≠ 2 by decide, show (0 : Fin 8) ≠ 1 by decide,
      show (1 : Fin 8) ≠ 2 by decide, if_true, if_false]
  · simp

end Shape

end FCD

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

section Bool

variable {A : Type} [LT2.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

local notation "M" => atmData 2 A

theorem const_mem (b : A) : ∃ φ ∈ constsE A, cvN b ∈ atomVars φ :=
  ⟨_, List.mem_map.mpr ⟨b, mem_els b, rfl⟩, by simp [atomVars]⟩

theorem constsE_ne : constsE A ≠ [] := by
  simp [constsE, els_ne_nil]

theorem tape_mem (h a' : A) (p : A) (hp : p ≠ h) (q' h' : A) :
    xvN p ∈ atomVars (wAtomE q' h' h a') := by
  simp only [wAtomE, atomVars, List.mem_cons, List.mem_map]
  exact Or.inr (Or.inr ⟨p, mem_els p, by simp [tapeN, hp]⟩)

theorem headStep_vars (q h a q' h' a' : A) (body : List Atom) (hc : ∀ φ ∈ constsE A, φ ∈ body)
    (hw : wAtomE q' h' h a' ∈ body) : ∀ x ∈ headStepE q h a, ∃ φ ∈ body, x ∈ atomVars φ := by
  intro x hx
  simp only [headStepE, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | rfl | ⟨p, -, rfl⟩
  · obtain ⟨φ, hφ, h'⟩ := const_mem (A := A) q; exact ⟨φ, hc φ hφ, h'⟩
  · obtain ⟨φ, hφ, h'⟩ := const_mem (A := A) h; exact ⟨φ, hc φ hφ, h'⟩
  · by_cases hp : p = h
    · simp only [tapeN, hp, if_true]
      obtain ⟨φ, hφ, h'⟩ := const_mem (A := A) a; exact ⟨φ, hc φ hφ, h'⟩
    · simp only [tapeN, hp, if_false]
      exact ⟨_, hw, tape_mem h a' p hp q' h'⟩

theorem wAtom_wf (q' h' h a' : A) :
    (hInst A).program.AtomWF (wAtomE q' h' h a') := by
  show (1, _) ∈ (hInst A).program.rels
  rw [hInst, eval_rels]
  simp [headStepE]

theorem consts_wf (φ : Atom) (hφ : φ ∈ constsE A) : (hInst A).program.AtomWF φ := by
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hφ
  trivial

theorem hInst_bool : (hInst A).program.IsBooleanProgram := by
  have hrels : (hInst A).program.rels = [(0, 0), (1, (els A).length + 2)] := eval_rels _
  refine ⟨by rw [hrels]; simp, by show (_, 0) ∈ _; rw [hrels]; simp [hInst, eval_ans], ?_⟩
  intro ρ hρ
  rw [hInst, mem_rules] at hρ
  rcases hρ with ⟨q, -, rfl⟩ | ⟨q, h, a, q', h', a', -, -, rfl⟩ | ⟨q, h, a, ⟨-, q', h', a', hs⟩, rfl⟩ |
    ⟨q0, -, rfl⟩
  · refine ⟨by show (1, _) ∈ _; rw [hrels]; simp, by simp [constsE_ne], fun φ hφ => ?_, ?_⟩
    · rcases List.mem_append.mp hφ with hφ | hφ
      · exact consts_wf φ hφ
      · simp only [xsE, hvE, List.mem_append, List.mem_map, List.mem_singleton] at hφ
        rcases hφ with ⟨a, -, rfl⟩ | rfl <;> trivial
    · intro x hx
      simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | rfl | ⟨p, -, rfl⟩
      · obtain ⟨φ, hφ, h'⟩ := const_mem (A := A) q
        exact ⟨φ, List.mem_append_left _ hφ, h'⟩
      · exact ⟨hvE, by simp, by simp [hvE, atomVars]⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_append_left _
          (List.mem_map.mpr ⟨p, mem_els p, rfl⟩)), by simp [atomVars]⟩
  · refine ⟨by show (1, _) ∈ _; rw [hrels]; simp [headStepE], by simp [constsE_ne],
      fun φ hφ => ?_, headStep_vars q h a q' h' a' _ (fun φ hφ => List.mem_append_left _ hφ)
        (by simp)⟩
    rcases List.mem_append.mp hφ with hφ | hφ
    · exact consts_wf φ hφ
    · simp only [List.mem_singleton] at hφ; subst hφ; exact wAtom_wf _ _ _ _
  · obtain ⟨h1, h2, h3⟩ := univ_props (x0 A 8) q h a
    refine ⟨?_, ?_, fun φ hφ => ?_, ?_⟩
    · show (_, _) ∈ _; rw [h1, h2, hrels]; simp [headStepE]
    · obtain ⟨φ, hφ⟩ := List.exists_mem_of_ne_nil _ (constsE_ne (A := A))
      exact List.ne_nil_of_mem ((h3 φ).mpr (Or.inl hφ))
    · rcases (h3 φ).mp hφ with hφ | ⟨q'', h'', a'', -, rfl⟩
      · exact consts_wf φ hφ
      · exact wAtom_wf _ _ _ _
    · rw [h2]
      exact headStep_vars q h a q' h' a' _ (fun φ hφ => (h3 φ).mpr (Or.inl hφ))
        ((h3 _).mpr (Or.inr ⟨q', h', a', hs, rfl⟩))
  · refine ⟨by show (0, _) ∈ _; rw [hrels]; simp, by simp [constsE_ne], fun φ hφ => ?_,
      by simp⟩
    rcases List.mem_append.mp hφ with hφ | hφ
    · exact consts_wf φ hφ
    · simp only [List.mem_singleton] at hφ; subst hφ
      show (1, _) ∈ (hInst A).program.rels
      rw [hrels]; simp

end Bool

end FCD
