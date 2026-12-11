import Proof.Interp

/-!
# The relations of the interpreted structure
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

variable {P : Problem.Param} {tc : Problem.TwoCycle P.q} {c : ℕ}
  {A : Type} [Language.stGraph.Structure A] [LinearOrder A]

section Eqns

variable (P tc c)

open Classical in
theorem rf_le (ts : Fin 2 → Tag P c) : (interp P tc c).relFormula (Spec.sLe P) ts =
    if (ts 0).rk < (ts 1).rk then ⊤
    else if ts 0 = ts 1 then fo%⟨u, v⟩ ltF⟨u, v⟩ ∨ (u ≐ v ∧ leF⟨u[1], v[1]⟩) else ⊥ := rfl

open Classical in
theorem rf_fact (ts : Fin 1 → Tag P c) : (interp P tc c).relFormula (Spec.sFact P) ts =
    if (ts 0).isPos = 0 then ⊤ else ⊥ := rfl

open Classical in
theorem rf_atom (j) (ts : Fin 1 → Tag P c) : (interp P tc c).relFormula (Spec.sAtom P j) ts =
    if (ts 0).atomIdx = some j then ⊤ else ⊥ := rfl

theorem rf_arg (j t) (ts : Fin 2 → Tag P c) : (interp P tc c).relFormula (Spec.sArg P j t) ts =
    argF P tc c j t (ts 0) (ts 1) := rfl

open Classical in
theorem rf_ann (ts : Fin 2 → Tag P c) : (interp P tc c).relFormula (Spec.sAnn P) ts =
    if (ts 0).isPos = 0 ∧ (ts 1).isPos = 1 then ⊤ else ⊥ := rfl

theorem dom_eq (t : Tag P c) : (interp P tc c).domFormula t = domF P tc c t := rfl

end Eqns

section Rel

variable (x y : (interp P tc c).MapRel A)

theorem le_iff : Spec.Le (q := P) x y ↔ x.1.1.rk < y.1.1.rk ∨
    (x.1.1 = y.1.1 ∧ (x.1.2 0 < y.1.2 0 ∨ (x.1.2 0 = y.1.2 0 ∧ x.1.2 1 ≤ y.1.2 1))) := by
  unfold Spec.Le
  rw [RelFOInterpretation.relMap_mapRel, rf_le]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h1 : x.1.1.rk < y.1.1.rk
  · simp [h1]
  · by_cases h2 : x.1.1 = y.1.1
    · simp only [h1, h2, if_false, if_true, false_or, true_and]
      simp
    · simp [h1, h2]

theorem isFact_iff' : Spec.IsFact (q := P) x ↔ x.1.1.isPos = 0 := by
  unfold Spec.IsFact
  rw [RelFOInterpretation.relMap_mapRel]
  rw [rf_fact]
  simp only [Matrix.cons_val_fin_one]
  split_ifs with h <;> simp [h]

theorem isAtom_iff' (j : Fin P.q.length) : Spec.IsAtom j x ↔ x.1.1.atomIdx = some j := by
  unfold Spec.IsAtom
  rw [RelFOInterpretation.relMap_mapRel]
  rw [rf_atom]
  simp only [Matrix.cons_val_fin_one]
  split_ifs with h <;> simp [h]

theorem ann_iff' : Spec.Ann (q := P) x y ↔ x.1.1.isPos = 0 ∧ y.1.1.isPos = 1 := by
  unfold Spec.Ann
  rw [RelFOInterpretation.relMap_mapRel]
  rw [rf_ann]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs with h <;> simp [h]

theorem arg_fact {j j' : Fin P.q.length} (t : Fin (P.q.atom j).arity) {ka kb : Kind}
    (hx : x.1.1 = .fact j' ka kb) :
    Spec.Arg j t x y ↔ j' = j ∧
      ((tc.Fp (varAt P j t) ∧ ¬ tc.Gp (varAt P j t) ∧ y.1.1 = .node ka ∧
          y.1.2 0 = x.1.2 0 ∧ y.1.2 1 = x.1.2 0) ∨
       (¬ tc.Fp (varAt P j t) ∧ tc.Gp (varAt P j t) ∧ y.1.1 = .node kb ∧
          y.1.2 0 = x.1.2 1 ∧ y.1.2 1 = x.1.2 1) ∨
       (¬ tc.Fp (varAt P j t) ∧ ¬ tc.Gp (varAt P j t) ∧ y.1.1 = .pair ka kb ∧
          y.1.2 0 = x.1.2 0 ∧ y.1.2 1 = x.1.2 1)) := by
  unfold Spec.Arg
  rw [RelFOInterpretation.relMap_mapRel]
  rw [rf_arg]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hx]
  simp only [argF]
  by_cases hj : j' = j
  · subst hj
    by_cases hF : tc.Fp (varAt P j' t) <;> by_cases hG : tc.Gp (varAt P j' t) <;>
      simp only [hF, hG, if_true, if_false, true_and, not_true, not_false_eq_true, false_and,
        and_false, false_or, or_false, Formula.realize_bot]
    · by_cases ht : y.1.1 = .node ka
      · simp only [ht, if_true, Formula.realize_inf, Formula.realize_equal, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one, true_and]
      · simp [ht]
    · by_cases ht : y.1.1 = .node kb
      · simp only [ht, if_true, Formula.realize_inf, Formula.realize_equal, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one, true_and]
      · simp [ht]
    · by_cases ht : y.1.1 = .pair ka kb
      · simp only [ht, if_true, Formula.realize_inf, Formula.realize_equal, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one, true_and]
      · simp [ht]
  · simp [hj]

theorem arg_pos {j : Fin P.q.length} (t : Fin (P.q.atom j).arity) (hx : x.1.1.isPos = 1) :
    ¬ Spec.Arg j t x y := by
  unfold Spec.Arg
  rw [RelFOInterpretation.relMap_mapRel]
  rw [rf_arg]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  revert hx
  rcases x with ⟨⟨tg, w⟩, hw⟩
  cases tg <;> simp [OTag.isPos, argF]

end Rel

open Classical in
theorem dom_fact (j : Fin P.q.length) (ka kb : Kind) (w : Fin 2 → A) :
    (domF P tc c (.fact j ka kb)).Realize w ↔
      (ka = .top → ∀ a : A, w 0 ≤ a) ∧ (kb = .top → ∀ a : A, w 1 ≤ a) ∧
      ((depA P tc j ∨ ka = Kind.top) ∧ (depB P tc j ∨ kb = Kind.top)) ∧
      (j = tc.F → GR0 (ka.toNode (w 0)) (kb.toNode (w 1))) ∧
      (j ≠ tc.F → j = tc.G → GS0 (ka.toNode (w 0)) (kb.toNode (w 1))) := by
  have e0 : domF P tc c (.fact j ka kb) = canonF ka 0 ⊓ canonF kb 1 ⊓
      (if (depA P tc j ∨ ka = Kind.top) ∧ (depB P tc j ∨ kb = Kind.top) then ⊤ else ⊥) ⊓
      (if j = tc.F then r0F ka kb 0 1 else if j = tc.G then s0F ka kb 0 1 else ⊤) := rfl
  rw [e0, Formula.realize_inf, Formula.realize_inf, Formula.realize_inf, realize_canonF,
    realize_canonF]
  have e1 : (if (depA P tc j ∨ ka = Kind.top) ∧ (depB P tc j ∨ kb = Kind.top) then
      (⊤ : L0.Formula (Fin 2)) else ⊥).Realize w ↔
      ((depA P tc j ∨ ka = Kind.top) ∧ (depB P tc j ∨ kb = Kind.top)) := by
    split_ifs with h <;> simp [h]
  have e2 : (if j = tc.F then r0F ka kb (0 : Fin 2) 1 else if j = tc.G then s0F ka kb 0 1
      else (⊤ : L0.Formula (Fin 2))).Realize w ↔
      (j = tc.F → GR0 (ka.toNode (w 0)) (kb.toNode (w 1))) ∧
      (j ≠ tc.F → j = tc.G → GS0 (ka.toNode (w 0)) (kb.toNode (w 1))) := by
    split_ifs with h1 h2
    · rw [realize_r0F]; simp [h1]
    · rw [realize_s0F]; subst h2; simp [h1]
    · simp [h1, h2]
  rw [e1, e2]
  simp only [and_assoc]

theorem dom_pos {t : Tag P c} (ht : t.isPos = 1) (w : Fin 2 → A) :
    (domF P tc c t).Realize w := by
  cases t with
  | fact => simp [OTag.isPos] at ht
  | _ => simp [domF]

end Proof
