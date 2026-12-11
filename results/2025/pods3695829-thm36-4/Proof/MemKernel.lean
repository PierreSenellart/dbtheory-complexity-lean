import Proof.MemFormula2

/-!
# The kernel sentence

One sentence per field of `Cert`, each realized exactly when the field holds.
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

variable {q : Param} {β : Type}

theorem realize_ite {A : Type} [(Lk q).Structure A] {c : Prop} [Decidable c]
    {φ ψ : (Lk q).Formula β} {v : β → A} :
    (if c then φ else ψ).Realize v ↔ if c then φ.Realize v else ψ.Realize v := by
  split_ifs <;> rfl

theorem ite_true_iff {c P : Prop} [Decidable c] : (if c then P else True) ↔ (c → P) := by
  by_cases h : c <;> simp [h]

theorem ite_false_iff {c P : Prop} [Decidable c] : (if c then P else False) ↔ (c ∧ P) := by
  by_cases h : c <;> simp [h]

/-- The variables of an atom, grounded by the variables of a rule. -/
def grv {r : RI q} (zv : Fin (nv q r) → β) (a : Atom) (m : ℕ) : Fin m → β :=
  fun i => zv (toV q r (a.args.getD i 0))

/-- The bit added to a multiplicity, as a formula. -/
noncomputable def addF (E : EI q) (t : Fin (ar q E.1) → β) (p a b : β) : (Lk q).Formula β :=
  posF p ⊓ multF E t p ⊓ isMinF a ⊓ rkF p b

/-- The leaves contributed by a body atom, as a formula. -/
noncomputable def termF (r : RI q) (zv : Fin (nv q r) → β) (E : EI q) (xv : Fin (ar q E.1) → β)
    (j : Fin (bl q r)) (a b : β) : (Lk q).Formula β :=
  (Formula.iSup fun P : II q => if (atomAt q r j).pred = P.1 then
      cntF P E (grv zv (atomAt q r j) (ar q P.1)) xv a b else ⊥) ⊔
    (if (atomAt q r j).pred = E.1 then
      (Formula.iInf fun i : Fin (ar q E.1) => fEq (grv zv (atomAt q r j) (ar q E.1) i) (xv i)) ⊓
        minWF a b else ⊥)

/-- The bijection certifying a rank, as a formula. -/
noncomputable def bijOKF (p b : β) : (Lk q).Formula β :=
  all1 (all1 ((bijF (Sum.inl (Sum.inl p)) (Sum.inl (Sum.inr ())) (Sum.inr ())).imp
      ((posF (Sum.inl (Sum.inr ())) ⊓ leSF (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl p)) ⊓
        ∼(fEq (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl p)))) ⊓
       (ordF (Sum.inr ()) (Sum.inl (Sum.inl b)) ⊓ ∼(fEq (Sum.inr ()) (Sum.inl (Sum.inl b))))))) ⊓
  all1 ((posF (Sum.inr ())).imp ((leSF (Sum.inr ()) (Sum.inl p)).imp
      ((∼(fEq (Sum.inr ()) (Sum.inl p))).imp
        (ex1 (bijF (Sum.inl (Sum.inl p)) (Sum.inl (Sum.inr ())) (Sum.inr ())))))) ⊓
  all1 ((ordF (Sum.inr ()) (Sum.inl b)).imp ((∼(fEq (Sum.inr ()) (Sum.inl b))).imp
      (ex1 (bijF (Sum.inl (Sum.inl p)) (Sum.inr ()) (Sum.inl (Sum.inr ())))))) ⊓
  all1 (all1 (all1 ((bijF (Sum.inl (Sum.inl (Sum.inl p))) (Sum.inl (Sum.inl (Sum.inr ())))
      (Sum.inl (Sum.inr ()))).imp ((bijF (Sum.inl (Sum.inl (Sum.inl p)))
        (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ())).imp
      (fEq (Sum.inl (Sum.inr ())) (Sum.inr ())))))) ⊓
  all1 (all1 (all1 ((bijF (Sum.inl (Sum.inl (Sum.inl p))) (Sum.inl (Sum.inl (Sum.inr ())))
      (Sum.inr ())).imp ((bijF (Sum.inl (Sum.inl (Sum.inl p))) (Sum.inl (Sum.inr ()))
        (Sum.inr ())).imp (fEq (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())))))))

section Realize

variable {A : Type} [(L q).Structure A] (ρ : (blk q).Assignment A) (v : β → A)

theorem realize_grv {r : RI q} (zv : Fin (nv q r) → β) (a : Atom) (m : ℕ) :
    (fun k => v (grv zv a m k)) = gr q r (fun k => v (zv k)) a m := rfl

theorem realize_addF (E : EI q) (t : Fin (ar q E.1) → β) (p a b : β) :
    @Formula.Realize _ A (expS ρ) _ (addF E t p a b) v ↔
      AddB ρ E (fun k => v (t k)) (v p) (v a, v b) := by
  letI := expS ρ
  rw [addF]
  simp only [Formula.realize_inf, realize_posF, realize_multF, realize_isMinF, realize_rkF]
  unfold AddB
  simp only [and_assoc]

theorem realize_termF (r : RI q) (zv : Fin (nv q r) → β) (E : EI q) (xv : Fin (ar q E.1) → β)
    (j : Fin (bl q r)) (a b : β) :
    @Formula.Realize _ A (expS ρ) _ (termF r zv E xv j a b) v ↔
      TermB ρ r (fun k => v (zv k)) E (fun k => v (xv k)) j (v a, v b) := by
  letI := expS ρ
  rw [termF]
  simp only [Formula.realize_sup, Formula.realize_iSup, realize_ite, realize_cntF,
    Formula.realize_bot, ite_false_iff, Formula.realize_inf, Formula.realize_iInf, realize_fEq,
    realize_minWF]
  unfold TermB
  constructor
  · rintro (⟨P, h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨P, h1, h2⟩
    · exact Or.inr ⟨h1, funext h2, h3⟩
  · rintro (⟨P, h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨P, h1, h2⟩
    · exact Or.inr ⟨h1, fun i => congrFun h2 i, h3⟩

theorem realize_bijOKF (p b : β) :
    @Formula.Realize _ A (expS ρ) _ (bijOKF (q := q) p b) v ↔ BijOK ρ (v p) (v b) := by
  letI := expS ρ
  rw [bijOKF]
  simp only [Formula.realize_inf, realize_all1, realize_ex1, Formula.realize_imp,
    Formula.realize_not, realize_bijF, realize_posF, realize_leSF, realize_fEq, realize_ordF,
    Sum.elim_inl, Sum.elim_inr]
  unfold BijOK
  simp only [and_assoc]

end Realize

end ProofDC.Mem
