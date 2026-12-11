import Proof.MemKernel2

/-!
# The kernel sentence: the clauses on sums, choices and counts
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

section WP

variable {q : Param} {γ : Type} {A : Type} [(L q).Structure A] (ρ : (blk q).Assignment A)
  (v : γ → A)

theorem wp_accF (E : EI q) (xs : Fin (ar q E.1) → γ) (p : γ) :
    wp ρ v (accF E (fun i => Sum.inl (xs i)) (Sum.inl p) (Sum.inr 0) (Sum.inr 1)) =
      GAcc ρ E (fun i => v (xs i)) (v p) := by
  funext w
  apply propext
  rw [wp, realize_accF]
  rfl

theorem wp_accCF (E : EI q) (xs : Fin (ar q E.1) → γ) (p : γ) :
    wp ρ v (accCF E (fun i => Sum.inl (xs i)) (Sum.inl p) (Sum.inr 0) (Sum.inr 1)) =
      GAccC ρ E (fun i => v (xs i)) (v p) := by
  funext w
  apply propext
  rw [wp, realize_accCF]
  rfl

theorem wp_addF (E : EI q) (xs : Fin (ar q E.1) → γ) (p : γ) :
    wp ρ v (addF E (fun i => Sum.inl (xs i)) (Sum.inl p) (Sum.inr 0) (Sum.inr 1)) =
      AddB ρ E (fun i => v (xs i)) (v p) := by
  funext w
  apply propext
  rw [wp, realize_addF]
  rfl

theorem wp_psF (r : RI q) (j : Fin (bl q r)) (E : EI q) (zs : Fin (nv q r) → γ)
    (xs : Fin (ar q E.1) → γ) :
    wp ρ v (psF r j E (fun i => Sum.inl (zs i)) (fun i => Sum.inl (xs i)) (Sum.inr 0) (Sum.inr 1)) =
      GPS ρ r j E (fun i => v (zs i)) (fun i => v (xs i)) := by
  funext w
  apply propext
  rw [wp, realize_psF]
  rfl

theorem wp_pcF (r : RI q) (j : Fin (bl q r)) (E : EI q) (zs : Fin (nv q r) → γ)
    (xs : Fin (ar q E.1) → γ) :
    wp ρ v (pcF r j E (fun i => Sum.inl (zs i)) (fun i => Sum.inl (xs i)) (Sum.inr 0) (Sum.inr 1)) =
      GPC ρ r j E (fun i => v (zs i)) (fun i => v (xs i)) := by
  funext w
  apply propext
  rw [wp, realize_pcF]
  rfl

theorem wp_termF (r : RI q) (j : Fin (bl q r)) (E : EI q) (zs : Fin (nv q r) → γ)
    (xs : Fin (ar q E.1) → γ) :
    wp ρ v (termF r (fun i => Sum.inl (zs i)) E (fun i => Sum.inl (xs i)) j (Sum.inr 0) (Sum.inr 1)) =
      TermB ρ r (fun i => v (zs i)) E (fun i => v (xs i)) j := by
  funext w
  apply propext
  rw [wp, realize_termF]
  rfl

end WP

variable (q : Param)

/-- The running sums start with the least position. -/
noncomputable def kAccBase : (Lk q).Sentence :=
  Formula.iInf fun E : EI q => allT (ar q E.1) (all1 ((isMinF (Sum.inr ())).imp
    (all1 (all1 ((accF E (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) (Sum.inl (Sum.inl (Sum.inr ())))
        (Sum.inl (Sum.inr ())) (Sum.inr ())).iff
      (addF E (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) (Sum.inl (Sum.inl (Sum.inr ())))
        (Sum.inl (Sum.inr ())) (Sum.inr ())))))))

/-- The running sums step along the order. -/
noncomputable def kAccStep : (Lk q).Sentence :=
  Formula.iInf fun E : EI q => allT (ar q E.1) (all1 (all1 ((succF (Sum.inl (Sum.inr ())) (Sum.inr ())).imp
    (rippleF
      (accF E (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) (Sum.inl (Sum.inl (Sum.inr ())))
        (Sum.inr 0) (Sum.inr 1))
      (addF E (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) (Sum.inl (Sum.inr ()))
        (Sum.inr 0) (Sum.inr 1))
      (accF E (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) (Sum.inl (Sum.inr ()))
        (Sum.inr 0) (Sum.inr 1))
      (accCF E (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) (Sum.inl (Sum.inr ()))
        (Sum.inr 0) (Sum.inr 1))))))

section Realize

variable {q} {A : Type} [(L q).Structure A] (ρ : (blk q).Assignment A) (v : Empty → A)

theorem realize_kAccBase : @Formula.Realize _ A (expS ρ) _ (kAccBase q) v ↔
    ∀ (E : EI q) x (p : A), isMinO (GOrd ρ) p → ∀ w, GAcc ρ E x p w ↔ AddB ρ E x p w := by
  letI := expS ρ
  rw [kAccBase]
  simp only [Formula.realize_iInf, realize_allT, realize_all1, Formula.realize_imp,
    realize_isMinF, Formula.realize_iff, realize_accF, realize_addF, Sum.elim_inl, Sum.elim_inr,
    Prod.forall]

theorem realize_kAccStep : @Formula.Realize _ A (expS ρ) _ (kAccStep q) v ↔
    ∀ (E : EI q) x (p p' : A), succO (GOrd ρ) p p' →
      Ripple (GOrd ρ) (GAcc ρ E x p) (AddB ρ E x p') (GAcc ρ E x p') (GAccC ρ E x p') := by
  letI := expS ρ
  rw [kAccStep]
  simp only [Formula.realize_iInf, realize_allT, realize_all1, Formula.realize_imp,
    realize_succF, realize_rippleF, Sum.elim_inl, Sum.elim_inr]
  simp only [wp_accF, wp_addF, wp_accCF, Sum.elim_inl, Sum.elim_inr]

end Realize

end ProofDC.Mem
