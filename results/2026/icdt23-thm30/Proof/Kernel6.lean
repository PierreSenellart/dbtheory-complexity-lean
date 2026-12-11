import Proof.Kernel5

/-!
# Realization of the kernel sentence
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Problem

namespace Kr

variable {k : ℕ} {A : Type} [Language.negQuery.Structure A] [Fintype A]
  {ρ : (blk k).Assignment A}

theorem rz_bindP {Q : Type} [Finite Q] (φ : (L' k).Formula (V (Q ⊕ Unit))) (v : V Empty → A) :
    Rz ρ (bindP φ) v ↔ ∀ s : Q → A, Rz ρ φ (Sum.elim v s ∘ gP) := by
  letI := kStr ρ
  simp only [Rz, bindP, Formula.realize_iAlls, Formula.realize_relabel]

@[simp] theorem valP_param {Q : Type} (v : V Empty → A) (s : Q → A) (i : Q) :
    (Sum.elim v s ∘ gP) (.inl (.inl i)) = s i := rfl

@[simp] theorem valP_nb {Q : Type} (v : V Empty → A) (s : Q → A) (u : Unit) :
    (Sum.elim v s ∘ gP) (.inl (.inr u)) = v (.inr 0) := rfl

@[simp] theorem valP_named {Q : Type} (v : V Empty → A) (s : Q → A) (n : ℕ) :
    (Sum.elim v s ∘ gP) (.inr n) = v (.inr n) := rfl

variable (hwf : Spec.WellFormedStr A)

theorem rz_critBody (w : V (PmS k) → A) :
    Rz ρ critBody w ↔ ((∀ i, Spec.IsPos (w (.inl (.inl i)))) →
      (Spec.pres hwf).CertCrit (fun i => w (.inl (.inl i))) (w (.inl (.inr ())))
        (Erel ρ fun i => w (.inl (.inl i))) (Orel ρ fun i => w (.inl (.inl i)))
        (Hrel ρ fun i => w (.inl (.inl i)))) := by
  simp only [critBody, rz_imp, rz_iInf, rz_isPos]
  rw [rz_certCrit hwf (fun i : Fin k => (Sum.inl i : PmS k)) (Sum.inr ())
    (fun c c' x p x' p' w => rz_eAt) (fun c c' x p x' p' w => rz_oAt) (fun c x x' w => rz_hAt)]

theorem fin1_eq (a : A) : (fun _ : Fin 1 => a) = ![a] := by
  funext i; fin_cases i; rfl

theorem rz_certUF (i : Fin (k + 1)) (w : V (PmU k) → A) :
    Rz ρ (certUF i) w ↔ (Spec.pres hwf).CertU (w (.inl (.inl i))) (w (.inl (.inr ())))
      (E1rel ρ ![w (.inl (.inl i))]) (O1rel ρ ![w (.inl (.inl i))]) := by
  simp only [certUF, rz_sup, rz_inf, rz_not, rz_spa_inl hwf]
  rw [rz_cax hwf (fun _ : Fin 1 => (Sum.inl i : PmU k)) (Sum.inr ())
    (E := E1rel ρ) (O := O1rel ρ)
    (fun c c' x p x' p' w => rz_e1At) (fun c c' x p x' p' w => rz_o1At),
    rz_links hwf (fun _ : Fin 1 => (Sum.inl i : PmU k)) (E := E1rel ρ)
    (fun c c' x p x' p' w => rz_e1At)]
  simp only [fin1_eq, Pres.CertU]

theorem rz_unifBody (w : V (PmU k) → A) :
    Rz ρ unifBody w ↔ ((∀ i, Spec.IsPos (w (.inl (.inl i)))) →
      (∀ i j, i = j ∨ w (.inl (.inl i)) ≠ w (.inl (.inl j))) →
      ∃ i, (Spec.pres hwf).CertU (w (.inl (.inl i))) (w (.inl (.inr ())))
        (E1rel ρ ![w (.inl (.inl i))]) (O1rel ρ ![w (.inl (.inl i))])) := by
  simp only [unifBody, rz_imp, rz_iInf, rz_iSup, rz_isPos, rz_sup, rz_bool, rz_not, rz_eq,
    decide_eq_true_eq, rz_certUF hwf]

theorem rz_safe (v : V Empty → A) :
    Rz ρ safeF v ↔ ∀ x p : A, Spec.IsNeg x → (Spec.pres hwf).valid x p →
      ((Spec.pres hwf).tm x p).IsVar →
      ∃ y p', Spec.IsPos y ∧ (Spec.pres hwf).valid y p' ∧
        (Spec.pres hwf).tm y p' = (Spec.pres hwf).tm x p := by
  simp only [safeF, rz_allN, rz_exN, rz_imp, rz_inf, rz_isNeg, rz_isPos, rz_valid hwf,
    rz_isVar hwf, rz_same hwf (x := .inr 3) (p := .inr 4) (x' := .inr 1) (p' := .inr 2)
      (by simp) (by simp) (by simp) (by simp),
    Function.update_apply, reduceCtorEq, if_false, Sum.inr.injEq]
  simp

theorem rz_negUniq (v : V Empty → A) :
    Rz ρ negUniqF v ↔ ∀ x y : A, Spec.IsNeg x → Spec.IsNeg y → x = y := by
  simp only [negUniqF, rz_allN, rz_imp, rz_isNeg, rz_eq, Function.update_apply, reduceCtorEq,
    if_false, Sum.inr.injEq]
  simp

/-- The meaning of the kernel, apart from well-formedness. -/
def RestProp (hwf : Spec.WellFormedStr A) (ρ : (blk k).Assignment A) : Prop :=
  (∀ x p : A, Spec.IsNeg x → (Spec.pres hwf).valid x p → ((Spec.pres hwf).tm x p).IsVar →
      ∃ y p', Spec.IsPos y ∧ (Spec.pres hwf).valid y p' ∧
        (Spec.pres hwf).tm y p' = (Spec.pres hwf).tm x p) ∧
    (∀ x y : A, Spec.IsNeg x → Spec.IsNeg y → x = y) ∧
    ∀ nb : A, Spec.IsNeg nb →
      (∀ xs : Fin (k + 1) → A, (∀ i, Spec.IsPos (xs i)) → (∀ i j, i = j ∨ xs i ≠ xs j) →
        ∃ i, (Spec.pres hwf).CertU (xs i) nb (E1rel ρ ![xs i]) (O1rel ρ ![xs i])) ∧
      (∀ s : Fin k → A, (∀ i, Spec.IsPos (s i)) →
        (Spec.pres hwf).CertCrit s nb (Erel ρ s) (Orel ρ s) (Hrel ρ s))

theorem rz_rest (v : V Empty → A) : Rz ρ restF v ↔ RestProp hwf ρ := by
  simp only [restF, rz_inf, rz_safe hwf, rz_negUniq, rz_allN, rz_imp, rz_isNeg,
    rz_bindP, rz_unifBody hwf, rz_critBody hwf, valP_param, valP_nb, Function.update_self,
    RestProp]

end Kr

end Problem
