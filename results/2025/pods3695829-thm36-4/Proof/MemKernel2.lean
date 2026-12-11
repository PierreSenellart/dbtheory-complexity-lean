import Proof.MemKernel

/-!
# The kernel sentence: the clauses
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

variable (q : Param)

/-- The flag is not set. -/
noncomputable def kValid : (Lk q).Sentence := ∼(fL (relInvalid q) (![] : Fin 0 → Empty))

/-- The guessed order is linear. -/
noncomputable def kLin : (Lk q).Sentence :=
  all1 (ordF (Sum.inr ()) (Sum.inr ())) ⊓
  all1 (all1 (all1 ((ordF (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ()))).imp
    ((ordF (Sum.inl (Sum.inr ())) (Sum.inr ())).imp
      (ordF (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ())))))) ⊓
  all1 (all1 ((ordF (Sum.inl (Sum.inr ())) (Sum.inr ())).imp
    ((ordF (Sum.inr ()) (Sum.inl (Sum.inr ()))).imp (fEq (Sum.inl (Sum.inr ())) (Sum.inr ()))))) ⊓
  all1 (all1 (ordF (Sum.inl (Sum.inr ())) (Sum.inr ()) ⊔ ordF (Sum.inr ()) (Sum.inl (Sum.inr ()))))

/-- Every entry of the tuple is given. -/
noncomputable def kTupEx : (Lk q).Sentence :=
  Formula.iInf fun j => ex1 (∼(posF (Sum.inr ())) ⊓ tupF j (Sum.inr ()))

/-- Every entry of the tuple is unique. -/
noncomputable def kTupUniq : (Lk q).Sentence :=
  Formula.iInf fun j => all1 (all1 ((∼(posF (Sum.inl (Sum.inr ())))).imp
    ((tupF j (Sum.inl (Sum.inr ()))).imp ((∼(posF (Sum.inr ()))).imp
      ((tupF j (Sum.inr ())).imp (fEq (Sum.inl (Sum.inr ())) (Sum.inr ())))))))

/-- The entries of the tuple are in the active domain. -/
noncomputable def kTupDom : (Lk q).Sentence :=
  Formula.iInf fun j => all1 ((∼(posF (Sum.inr ()))).imp ((tupF j (Sum.inr ())).imp
    (domF (Sum.inr ()))))

/-- The bag is included in the database. -/
noncomputable def kBag : (Lk q).Sentence :=
  Formula.iInf fun E : EI q => allT (ar q E.1) ((constTF (fun i => Sum.inr i)).imp
    (all1 ((posF (Sum.inr ())).imp ((multF E (fun i => Sum.inl (Sum.inr i)) (Sum.inr ())).imp
      (factF E (fun i => Sum.inl (Sum.inr i)))))))

/-- Every bit position has a rank. -/
noncomputable def kRkEx : (Lk q).Sentence :=
  all1 ((posF (Sum.inr ())).imp (ex1 (rkF (Sum.inl (Sum.inr ())) (Sum.inr ()))))

/-- Ranks are unique. -/
noncomputable def kRkUniq : (Lk q).Sentence :=
  all1 (all1 (all1 ((rkF (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ()))).imp
    ((rkF (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ())).imp
      (fEq (Sum.inl (Sum.inr ())) (Sum.inr ()))))))

/-- Ranks are certified. -/
noncomputable def kRkBij : (Lk q).Sentence :=
  all1 (all1 ((rkF (Sum.inl (Sum.inr ())) (Sum.inr ())).imp (bijOKF (Sum.inl (Sum.inr ())) (Sum.inr ()))))

section Realize

variable {q} {A : Type} [(L q).Structure A] (ρ : (blk q).Assignment A) (v : Empty → A)

theorem realize_kValid : @Formula.Realize _ A (expS ρ) _ (kValid q) v ↔ ¬ InvalidS (q := q) A := by
  letI := expS ρ
  rw [kValid, Formula.realize_not, realize_fL]
  unfold InvalidS
  rw [show (fun k : Fin 0 => v (![] k)) = (![] : Fin 0 → A) from Subsingleton.elim _ _]

theorem realize_kLin : @Formula.Realize _ A (expS ρ) _ (kLin q) v ↔ IsLinOrd (GOrd ρ) := by
  letI := expS ρ
  rw [kLin]
  simp only [Formula.realize_inf, Formula.realize_sup, realize_all1, Formula.realize_imp,
    realize_ordF, realize_fEq, Sum.elim_inl, Sum.elim_inr]
  unfold IsLinOrd
  simp only [and_assoc]

theorem realize_kTupEx : @Formula.Realize _ A (expS ρ) _ (kTupEx q) v ↔
    ∀ j : Fin (ar q q.query.answerPred), ∃ y : A, ¬ Pos q y ∧ TupS j y := by
  letI := expS ρ
  rw [kTupEx]
  simp only [Formula.realize_iInf, realize_ex1, Formula.realize_inf, Formula.realize_not,
    realize_posF, realize_tupF, Sum.elim_inr]

theorem realize_kTupUniq : @Formula.Realize _ A (expS ρ) _ (kTupUniq q) v ↔
    ∀ (j : Fin (ar q q.query.answerPred)) (y y' : A),
      ¬ Pos q y → TupS j y → ¬ Pos q y' → TupS j y' → y = y' := by
  letI := expS ρ
  rw [kTupUniq]
  simp only [Formula.realize_iInf, realize_all1, Formula.realize_imp, Formula.realize_not,
    realize_posF, realize_tupF, realize_fEq, Sum.elim_inl, Sum.elim_inr]

theorem realize_kTupDom : @Formula.Realize _ A (expS ρ) _ (kTupDom q) v ↔
    ∀ (j : Fin (ar q q.query.answerPred)) (y : A), ¬ Pos q y → TupS j y → Dom q y := by
  letI := expS ρ
  rw [kTupDom]
  simp only [Formula.realize_iInf, realize_all1, Formula.realize_imp, Formula.realize_not,
    realize_posF, realize_tupF, realize_domF, Sum.elim_inr]

theorem realize_kBag : @Formula.Realize _ A (expS ρ) _ (kBag q) v ↔
    ∀ (E : EI q) (x : Fin (ar q E.1) → A), (∀ i, ¬ Pos q (x i)) →
      ∀ p, Pos q p → MultS E x p → FactS E x := by
  letI := expS ρ
  rw [kBag]
  simp only [Formula.realize_iInf, realize_allT, Formula.realize_imp, realize_constTF,
    realize_all1, realize_posF, realize_multF, realize_factF, Sum.elim_inl, Sum.elim_inr]

theorem realize_kRkEx : @Formula.Realize _ A (expS ρ) _ (kRkEx q) v ↔
    ∀ p : A, Pos q p → ∃ b, GRk ρ p b := by
  letI := expS ρ
  rw [kRkEx]
  simp only [realize_all1, Formula.realize_imp, realize_posF, realize_ex1, realize_rkF,
    Sum.elim_inl, Sum.elim_inr]

theorem realize_kRkUniq : @Formula.Realize _ A (expS ρ) _ (kRkUniq q) v ↔
    ∀ p b b' : A, GRk ρ p b → GRk ρ p b' → b = b' := by
  letI := expS ρ
  rw [kRkUniq]
  simp only [realize_all1, Formula.realize_imp, realize_rkF, realize_fEq, Sum.elim_inl,
    Sum.elim_inr]

theorem realize_kRkBij : @Formula.Realize _ A (expS ρ) _ (kRkBij q) v ↔
    ∀ p b : A, GRk ρ p b → BijOK ρ p b := by
  letI := expS ρ
  rw [kRkBij]
  simp only [realize_all1, Formula.realize_imp, realize_rkF, realize_bijOKF, Sum.elim_inl,
    Sum.elim_inr]

end Realize

end ProofDC.Mem
