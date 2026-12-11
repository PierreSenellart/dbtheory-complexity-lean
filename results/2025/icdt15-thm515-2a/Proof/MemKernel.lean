import Proof.MemRel

/-!
# Membership: the existential second-order kernel over the expansion

The guessed relation `G` is the homomorphism of the most specific candidate into a negative
example, as a map from the product elements to the elements.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity Spec

/-- The kernel's vocabulary. -/
abbrev Lk : Language := Proof.ME.sum bB.lang

/-- An expanded symbol, in the kernel. -/
abbrev kE {n : ℕ} (R : Proof.ME.Relations n) : Lk.Relations n := Sum.inl R

/-- The guessed relation. -/
abbrev kG : Lk.Relations 2 := Sum.inr bR

/-- **The kernel.** -/
noncomputable def kernel : Lk.Sentence :=
  fo% (∀ p, ∀ v, ∀ v', (kG)(p, v) ∧ (kG)(p, v') → v ≐ v') ∧
    (∀ p, (kE meIsFn)(p) → ∃ v, (kE meIsEl)(v) ∧ (kG)(p, v)) ∧
    ((∃ p, (kE meBad)(p)) ∨
      (∃ k, (kE meIsEl)(k) ∧ (kE meHeadPos)(k) ∧ ∀ a, ∀ F, (kE mePf)(a, F) →
        ∀ k', (kE meHasEnt)(a, k') → ¬ (kE meArgTup)(F, k', k)) ∨
      (∃ E, (kE meNeg)(E) ∧ ∀ a, ∀ F, ∀ s, (kE mePf)(a, F) ∧ (kE meIsSel)(s) ∧
        (∀ k, (kE meHasEnt)(a, k) → ((∀ p, (kE meArgOf)(F, k, p) → ∀ v, (kE meApp)(s, k, v) →
          (kG)(p, v)) ∨ ∃ j, (kE meVc2)(E, F, k, s, j))) → (kE meConc)(E, a, s)))

section KRealize

variable {M : Type} [Proof.ME.Structure M] (ρ : bB.Assignment M)

theorem realize_vec3k {α : Type} {L' : Language} {_ : L'.Structure M} (v : α → M) (a b c : α) :
    (fun j => Term.realize v (![(Term.var a : L'.Term α), Term.var b, Term.var c] j)) =
      ![v a, v b, v c] := by
  funext j; fin_cases j <;> rfl

theorem realize_vec5 {α : Type} {L' : Language} {_ : L'.Structure M} (v : α → M) (a b c d e : α) :
    (fun j => Term.realize v (![(Term.var a : L'.Term α), Term.var b, Term.var c, Term.var d,
      Term.var e] j)) = ![v a, v b, v c, v d, v e] := by
  funext j; fin_cases j <;> rfl

theorem realize_kernel :
    @Sentence.Realize Lk M (bB.structure₁ (L := Proof.ME) ρ) kernel ↔
      (∀ p v v' : M, RA ρ p v ∧ RA ρ p v' → v = v') ∧
      (∀ p : M, RelMap meIsFn ![p] → ∃ v : M, RelMap meIsEl ![v] ∧ RA ρ p v) ∧
      ((∃ p : M, RelMap meBad ![p]) ∨
        (∃ k : M, RelMap meIsEl ![k] ∧ RelMap meHeadPos ![k] ∧ ∀ a F : M, RelMap mePf ![a, F] →
          ∀ k' : M, RelMap meHasEnt ![a, k'] → ¬ RelMap meArgTup ![F, k', k]) ∨
        (∃ E : M, RelMap meNeg ![E] ∧ ∀ a F s : M, RelMap mePf ![a, F] ∧ RelMap meIsSel ![s] ∧
          (∀ k : M, RelMap meHasEnt ![a, k] → ((∀ p : M, RelMap meArgOf ![F, k, p] →
            ∀ v : M, RelMap meApp ![s, k, v] → RA ρ p v) ∨
              ∃ j : M, RelMap meVc2 ![E, F, k, s, j])) →
            RelMap meConc ![E, a, s])) := by
  letI := bB.structure₁ (L := Proof.ME) ρ
  simp only [kernel, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_rel, Formula.realize_equal, Formula.realize_not, Formula.realize_sup,
    Formula.realize_iff, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3k,
    realize_vec5, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  all_goals exact Iff.rfl

end KRealize

end Proof
