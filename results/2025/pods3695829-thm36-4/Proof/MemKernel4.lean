import Proof.MemKernel3

/-!
# The kernel sentence: the clauses on the proof representation
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

variable (q : Param)

/-- The answer fact is reached, with the counts of the bag. -/
noncomputable def kRoot : (Lk q).Sentence :=
  allT (ar q q.query.answerPred)
    ((Formula.iInf fun j => ∼(posF (Sum.inr j)) ⊓ tupF j (Sum.inr j)).imp
      (reachF (Rq q) (fun j => Sum.inr j) ⊓
        Formula.iInf fun E : EI q => allT (ar q E.1) ((constTF (fun i => Sum.inr i)).imp
          (all1 ((isMaxF (Sum.inr ())).imp (all1 (all1
            ((cntF (Rq q) E (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))))
              (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) (Sum.inl (Sum.inr ())) (Sum.inr ())).iff
            (accF E (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) (Sum.inl (Sum.inl (Sum.inr ())))
              (Sum.inl (Sum.inr ())) (Sum.inr ()))))))))))

/-- A reached fact has a chosen rule instance. -/
noncomputable def kReach : (Lk q).Sentence :=
  Formula.iInf fun P : II q => allT (ar q P.1) ((reachF P (fun i => Sum.inr i)).imp
    (Formula.iSup fun r : RI q => if (rl q r).head.pred = P.1 then
      exT (nv q r) (choiceF r (fun k => Sum.inr k) ⊓
        Formula.iInf fun i : Fin (ar q P.1) =>
          fEq (grv (fun k => Sum.inr k) (rl q r).head (ar q P.1) i) (Sum.inl (Sum.inr i)))
    else ⊥))

/-- The constants of a chosen rule instance are in the active domain. -/
noncomputable def kChDom : (Lk q).Sentence :=
  Formula.iInf fun r : RI q => allT (nv q r) ((choiceF r (fun k => Sum.inr k)).imp
    (Formula.iInf fun j : Fin (bl q r) => Formula.iInf fun i : Fin (ar q (atomAt q r j).pred) =>
      domF (grv (fun k => Sum.inr k) (atomAt q r j) _ i)))

/-- The extensional atoms of a chosen rule instance are in the database. -/
noncomputable def kChFact : (Lk q).Sentence :=
  Formula.iInf fun r : RI q => allT (nv q r) ((choiceF r (fun k => Sum.inr k)).imp
    (Formula.iInf fun j : Fin (bl q r) => Formula.iInf fun E : EI q =>
      if (atomAt q r j).pred = E.1 then factF E (grv (fun k => Sum.inr k) (atomAt q r j) _)
      else ⊤))

/-- The intensional atoms of a chosen rule instance are reached. -/
noncomputable def kChReach : (Lk q).Sentence :=
  Formula.iInf fun r : RI q => allT (nv q r) ((choiceF r (fun k => Sum.inr k)).imp
    (Formula.iInf fun j : Fin (bl q r) => Formula.iInf fun P : II q =>
      if (atomAt q r j).pred = P.1 then reachF P (grv (fun k => Sum.inr k) (atomAt q r j) _)
      else ⊤))

/-- The intensional atoms of a chosen rule instance come before its head. -/
noncomputable def kChBefore : (Lk q).Sentence :=
  Formula.iInf fun r : RI q => allT (nv q r) ((choiceF r (fun k => Sum.inr k)).imp
    (Formula.iInf fun j : Fin (bl q r) => Formula.iInf fun P : II q => Formula.iInf fun Q : II q =>
      if (atomAt q r j).pred = P.1 then
        (if Q.1 = (rl q r).head.pred then
          beforeF P Q (grv (fun k => Sum.inr k) (atomAt q r j) _)
            (grv (fun k => Sum.inr k) (rl q r).head _)
        else ⊤)
      else ⊤))

/-- The strict order is transitive. -/
noncomputable def kTrans : (Lk q).Sentence :=
  Formula.iInf fun P : II q => Formula.iInf fun Q : II q => Formula.iInf fun S : II q =>
    allT (ar q P.1) (allT (ar q Q.1) (allT (ar q S.1)
      ((beforeF P Q (fun i => Sum.inl (Sum.inl (Sum.inr i))) (fun i => Sum.inl (Sum.inr i))).imp
        ((beforeF Q S (fun i => Sum.inl (Sum.inr i)) (fun i => Sum.inr i)).imp
          (beforeF P S (fun i => Sum.inl (Sum.inl (Sum.inr i))) (fun i => Sum.inr i))))))

/-- The strict order is irreflexive. -/
noncomputable def kIrrefl : (Lk q).Sentence :=
  Formula.iInf fun P : II q => allT (ar q P.1) (∼(beforeF P P (fun i => Sum.inr i) (fun i => Sum.inr i)))

/-- The first partial sum. -/
noncomputable def kPsBase : (Lk q).Sentence :=
  Formula.iInf fun r : RI q => allT (nv q r) ((choiceF r (fun k => Sum.inr k)).imp
    (Formula.iInf fun E : EI q => allT (ar q E.1) (Formula.iInf fun j : Fin (bl q r) =>
      if j.1 = 0 then
        all1 (all1 ((psF r j E (fun k => Sum.inl (Sum.inl (Sum.inl (Sum.inr k))))
            (fun i => Sum.inl (Sum.inl (Sum.inr i))) (Sum.inl (Sum.inr ())) (Sum.inr ())).iff
          (termF r (fun k => Sum.inl (Sum.inl (Sum.inl (Sum.inr k)))) E
            (fun i => Sum.inl (Sum.inl (Sum.inr i))) j (Sum.inl (Sum.inr ())) (Sum.inr ()))))
      else ⊤)))

/-- The partial sums step along the body. -/
noncomputable def kPsStep : (Lk q).Sentence :=
  Formula.iInf fun r : RI q => allT (nv q r) ((choiceF r (fun k => Sum.inr k)).imp
    (Formula.iInf fun E : EI q => allT (ar q E.1) (Formula.iInf fun j : Fin (bl q r) =>
      Formula.iInf fun j' : Fin (bl q r) =>
      if j'.1 = j.1 + 1 then
        rippleF
          (psF r j E (fun k => Sum.inl (Sum.inl (Sum.inr k))) (fun i => Sum.inl (Sum.inr i))
            (Sum.inr 0) (Sum.inr 1))
          (termF r (fun k => Sum.inl (Sum.inl (Sum.inr k))) E (fun i => Sum.inl (Sum.inr i)) j'
            (Sum.inr 0) (Sum.inr 1))
          (psF r j' E (fun k => Sum.inl (Sum.inl (Sum.inr k))) (fun i => Sum.inl (Sum.inr i))
            (Sum.inr 0) (Sum.inr 1))
          (pcF r j' E (fun k => Sum.inl (Sum.inl (Sum.inr k))) (fun i => Sum.inl (Sum.inr i))
            (Sum.inr 0) (Sum.inr 1))
      else ⊤)))

/-- The last partial sum is the count of the head. -/
noncomputable def kPsLast : (Lk q).Sentence :=
  Formula.iInf fun r : RI q => allT (nv q r) ((choiceF r (fun k => Sum.inr k)).imp
    (Formula.iInf fun E : EI q => allT (ar q E.1) (Formula.iInf fun j : Fin (bl q r) =>
      if j.1 + 1 = bl q r then
        Formula.iInf fun Q : II q => if Q.1 = (rl q r).head.pred then
          all1 (all1 ((cntF Q E (grv (fun k => Sum.inl (Sum.inl (Sum.inl (Sum.inr k))))
              (rl q r).head _) (fun i => Sum.inl (Sum.inl (Sum.inr i))) (Sum.inl (Sum.inr ()))
              (Sum.inr ())).iff
            (psF r j E (fun k => Sum.inl (Sum.inl (Sum.inl (Sum.inr k))))
              (fun i => Sum.inl (Sum.inl (Sum.inr i))) (Sum.inl (Sum.inr ())) (Sum.inr ()))))
        else ⊤
      else ⊤)))

section Realize

variable {q} {A : Type} [(L q).Structure A] (ρ : (blk q).Assignment A) (v : Empty → A)

theorem realize_kRoot : @Formula.Realize _ A (expS ρ) _ (kRoot q) v ↔
    ∀ t : Fin (ar q q.query.answerPred) → A, (∀ j, ¬ Pos q (t j) ∧ TupS j (t j)) →
      GReach ρ (Rq q) t ∧ ∀ (E : EI q) x, (∀ i, ¬ Pos q (x i)) → ∀ p, isMaxO (GOrd ρ) p →
        ∀ w, GCnt ρ (Rq q) E t x w ↔ GAcc ρ E x p w := by
  letI := expS ρ
  rw [kRoot]
  simp only [realize_allT, Formula.realize_imp, Formula.realize_iInf, Formula.realize_inf,
    Formula.realize_not, realize_posF, realize_tupF, realize_reachF, realize_constTF,
    realize_all1, realize_isMaxF, Formula.realize_iff, realize_cntF, realize_accF, Sum.elim_inl,
    Sum.elim_inr, Prod.forall]

theorem realize_kReach : @Formula.Realize _ A (expS ρ) _ (kReach q) v ↔
    ∀ (P : II q) x, GReach ρ P x → ∃ r : RI q, (rl q r).head.pred = P.1 ∧
      ∃ z, GChoice ρ r z ∧ gr q r z (rl q r).head (ar q P.1) = x := by
  letI := expS ρ
  rw [kReach]
  simp only [Formula.realize_iInf, realize_allT, Formula.realize_imp, realize_reachF,
    Formula.realize_iSup, realize_ite, Formula.realize_bot, ite_false_iff, realize_exT,
    Formula.realize_inf, realize_choiceF, realize_fEq, Sum.elim_inl, Sum.elim_inr]
  refine forall_congr' fun P => forall_congr' fun x => imp_congr_right fun _ =>
    exists_congr fun r => and_congr_right fun _ => exists_congr fun z => and_congr_right fun _ => ?_
  rw [funext_iff]
  rfl

theorem realize_kChDom : @Formula.Realize _ A (expS ρ) _ (kChDom q) v ↔
    ∀ (r : RI q) z, GChoice ρ r z → ∀ j (i : Fin (ar q (atomAt q r j).pred)),
      Dom q (gr q r z (atomAt q r j) _ i) := by
  letI := expS ρ
  rw [kChDom]
  simp only [Formula.realize_iInf, realize_allT, Formula.realize_imp, realize_choiceF,
    realize_domF, Sum.elim_inr]
  rfl

theorem realize_kChFact : @Formula.Realize _ A (expS ρ) _ (kChFact q) v ↔
    ∀ (r : RI q) z, GChoice ρ r z → ∀ j (E : EI q), (atomAt q r j).pred = E.1 →
      FactS E (gr q r z (atomAt q r j) (ar q E.1)) := by
  letI := expS ρ
  rw [kChFact]
  simp only [Formula.realize_iInf, realize_allT, Formula.realize_imp, realize_choiceF,
    realize_ite, realize_factF, Formula.realize_top, ite_true_iff, Sum.elim_inr]
  rfl

theorem realize_kChReach : @Formula.Realize _ A (expS ρ) _ (kChReach q) v ↔
    ∀ (r : RI q) z, GChoice ρ r z → ∀ j (P : II q), (atomAt q r j).pred = P.1 →
      GReach ρ P (gr q r z (atomAt q r j) (ar q P.1)) := by
  letI := expS ρ
  rw [kChReach]
  simp only [Formula.realize_iInf, realize_allT, Formula.realize_imp, realize_choiceF,
    realize_ite, realize_reachF, Formula.realize_top, ite_true_iff, Sum.elim_inr]
  rfl

theorem realize_kChBefore : @Formula.Realize _ A (expS ρ) _ (kChBefore q) v ↔
    ∀ (r : RI q) z, GChoice ρ r z → ∀ j (P Q : II q), (atomAt q r j).pred = P.1 →
      Q.1 = (rl q r).head.pred →
      GBefore ρ P Q (gr q r z (atomAt q r j) (ar q P.1)) (gr q r z (rl q r).head (ar q Q.1)) := by
  letI := expS ρ
  rw [kChBefore]
  simp only [Formula.realize_iInf, realize_allT, Formula.realize_imp, realize_choiceF,
    realize_ite, realize_beforeF, Formula.realize_top, ite_true_iff, Sum.elim_inr]
  rfl

theorem realize_kTrans : @Formula.Realize _ A (expS ρ) _ (kTrans q) v ↔
    ∀ (P Q S : II q) x y z, GBefore ρ P Q x y → GBefore ρ Q S y z → GBefore ρ P S x z := by
  letI := expS ρ
  rw [kTrans]
  simp only [Formula.realize_iInf, realize_allT, Formula.realize_imp, realize_beforeF,
    Sum.elim_inl, Sum.elim_inr]

theorem realize_kIrrefl : @Formula.Realize _ A (expS ρ) _ (kIrrefl q) v ↔
    ∀ (P : II q) x, ¬ GBefore ρ P P x x := by
  letI := expS ρ
  rw [kIrrefl]
  simp only [Formula.realize_iInf, realize_allT, Formula.realize_not, realize_beforeF,
    Sum.elim_inr]

theorem realize_kPsBase : @Formula.Realize _ A (expS ρ) _ (kPsBase q) v ↔
    ∀ (r : RI q) z, GChoice ρ r z → ∀ (E : EI q) x (j : Fin (bl q r)), j.1 = 0 →
      ∀ w, GPS ρ r j E z x w ↔ TermB ρ r z E x j w := by
  letI := expS ρ
  rw [kPsBase]
  simp only [Formula.realize_iInf, realize_allT, Formula.realize_imp, realize_choiceF,
    realize_ite, Formula.realize_top, ite_true_iff, realize_all1, Formula.realize_iff,
    realize_psF, realize_termF, Sum.elim_inl, Sum.elim_inr, Prod.forall]

theorem realize_kPsStep : @Formula.Realize _ A (expS ρ) _ (kPsStep q) v ↔
    ∀ (r : RI q) z, GChoice ρ r z → ∀ (E : EI q) x (j j' : Fin (bl q r)),
      j'.1 = j.1 + 1 →
      Ripple (GOrd ρ) (GPS ρ r j E z x) (TermB ρ r z E x j') (GPS ρ r j' E z x) (GPC ρ r j' E z x) := by
  letI := expS ρ
  rw [kPsStep]
  simp only [Formula.realize_iInf, realize_allT, Formula.realize_imp, realize_choiceF,
    realize_ite, Formula.realize_top, ite_true_iff, realize_rippleF, Sum.elim_inl, Sum.elim_inr]
  simp only [wp_psF, wp_termF, wp_pcF, Sum.elim_inl, Sum.elim_inr]

theorem realize_kPsLast : @Formula.Realize _ A (expS ρ) _ (kPsLast q) v ↔
    ∀ (r : RI q) z, GChoice ρ r z → ∀ (E : EI q) x (j : Fin (bl q r)),
      j.1 + 1 = bl q r → ∀ Q : II q, Q.1 = (rl q r).head.pred →
      ∀ w, GCnt ρ Q E (gr q r z (rl q r).head (ar q Q.1)) x w ↔ GPS ρ r j E z x w := by
  letI := expS ρ
  rw [kPsLast]
  simp only [Formula.realize_iInf, realize_allT, Formula.realize_imp, realize_choiceF,
    realize_ite, Formula.realize_top, ite_true_iff, realize_all1, Formula.realize_iff,
    realize_psF, realize_cntF, Sum.elim_inl, Sum.elim_inr, Prod.forall]
  rfl

end Realize

end ProofDC.Mem
