import Proof.CFEval

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# The first-order part of the check

`wfcF k` states, first-order, that the structure is well formed, that it has exactly
`(k + 1)/2` points of each of `S⁺` and `S⁻`, and that `ℓ` is positive in its encoding.
-/

namespace CF.Sys

open FirstOrder Language Structure DescriptiveComplexity

/-- The symbol `ellSgn`. -/
abbrev sEllSgn : LC.Relations 0 := Sum.inl Spec.cfEllSgn

/-- Exactly `r` elements satisfy `R`. -/
noncomputable def cntF (R : LC.Relations 1) (r : ℕ) : LC.Formula (Fin 3) :=
  Formula.iExs (Fin r)
    ((Formula.iInf fun i : Fin r => (u1 R (Sum.inr i) : LC.Formula (Fin 3 ⊕ Fin r))) ⊓
      ((Formula.iInf fun p : Fin r × Fin r =>
          if p.1 = p.2 then (⊤ : LC.Formula (Fin 3 ⊕ Fin r))
          else ∼(eqF (Sum.inr p.1) (Sum.inr p.2))) ⊓
        Formula.iAlls (Fin 1)
          ((u1 R (Sum.inr 0) : LC.Formula ((Fin 3 ⊕ Fin r) ⊕ Fin 1)).imp
            (Formula.iSup fun i : Fin r => eqF (Sum.inr 0) (Sum.inl (Sum.inr i))))))

/-- `ℓ` is positive, in its encoding: not negative, and with a nonzero numerator. -/
noncomputable def ellPosF : LC.Formula (Fin 3) :=
  ∼(Relations.formula sEllSgn ![]) ⊓
    Formula.iExs (Fin 1) (u1 sEllNum (Sum.inr 0) : LC.Formula (Fin 3 ⊕ Fin 1))

/-- The well-formedness sentence, as a formula. -/
noncomputable def wfSentF : LC.Formula (Fin 3) :=
  ((LHom.sumInl : Spec.cfLang →ᴸ LC).onSentence (Spec.coreSentence ⊓ Spec.shapeSentence)).relabel
    (Empty.elim : Empty → Fin 3)

/-- **The first-order check.** -/
noncomputable def wfcF (k : ℕ) : LC.Formula (Fin 3) :=
  wfSentF ⊓ (cntF sPos ((k + 1) / 2) ⊓ (cntF sNeg ((k + 1) / 2) ⊓ ellPosF))

section Realize

variable {A : Type} [Spec.cfLang.Structure A] [LinearOrder A] [Finite A]

theorem realize_cntF (R : LC.Relations 1) (r : ℕ) (v : Fin 3 → A) :
    (cntF R r).Realize v ↔ Nat.card {a : A // RelMap R ![a]} = r := by
  simp only [cntF, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iSup, realize_u1, realize_eqF,
    Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨x, hR, hinj, hsurj⟩
    have hinj' : Function.Injective x := by
      intro i j h
      by_contra hne
      have := hinj (i, j)
      simp only [hne, if_false, Formula.realize_not, realize_eqF, Sum.elim_inr] at this
      exact this h
    let e : Fin r → {a : A // RelMap R ![a]} := fun i => ⟨x i, hR i⟩
    have he : Function.Bijective e := by
      refine ⟨fun i j h => hinj' (congrArg Subtype.val h), fun a => ?_⟩
      obtain ⟨i, hi⟩ := hsurj (fun _ => a.1) a.2
      exact ⟨i, Subtype.ext hi.symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective e he), Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro h
    let e := (Finite.equivFinOfCardEq h).symm
    refine ⟨fun i => (e i).1, fun i => (e i).2, fun p => ?_, fun y hy => ?_⟩
    · by_cases hp : p.1 = p.2
      · simp [hp]
      · simp only [hp, if_false, Formula.realize_not, realize_eqF, Sum.elim_inr]
        intro h'
        exact hp (e.injective (Subtype.ext h'))
    · obtain ⟨i, hi⟩ := e.surjective ⟨y 0, hy⟩
      exact ⟨i, by show y 0 = (e i).1; rw [hi]⟩

theorem realize_ellSgn (v : Fin 3 → A) :
    (Relations.formula sEllSgn ![]).Realize v ↔ Spec.CFEllSgn A := by
  rw [Formula.realize_rel]
  have : (fun i => Term.realize v ((![] : Fin 0 → LC.Term (Fin 3)) i)) = (![] : Fin 0 → A) :=
    funext fun i => i.elim0
  rw [this]
  exact Iff.rfl

theorem realize_ellPosF (v : Fin 3 → A) :
    ellPosF.Realize v ↔ ¬ Spec.CFEllSgn A ∧ ∃ b : A, Spec.CFEllNum b := by
  simp only [ellPosF, Formula.realize_inf, Formula.realize_not, Formula.realize_iExs, realize_u1,
    realize_ellSgn]
  constructor
  · rintro ⟨h1, x, hx⟩
    exact ⟨h1, x 0, hx⟩
  · rintro ⟨h1, b, hb⟩
    exact ⟨h1, fun _ => b, hb⟩

theorem realize_wfSentF (v : Fin 3 → A) :
    wfSentF.Realize v ↔ Spec.CoreWF A ∧ Spec.ShapeWF A := by
  rw [wfSentF, Formula.realize_relabel]
  have : (v ∘ (Empty.elim : Empty → Fin 3)) = default := funext fun e => e.elim
  rw [this]
  have h := LHom.realize_onSentence (M := A) (LHom.sumInl : Spec.cfLang →ᴸ LC)
    (Spec.coreSentence ⊓ Spec.shapeSentence)
  rw [Sentence.Realize] at h
  rw [h, Sentence.realize_inf, Spec.realize_coreSentence, Spec.realize_shapeSentence]

theorem realize_wfcF (k : ℕ) (v : Fin 3 → A) :
    (wfcF k).Realize v ↔ (Spec.CoreWF A ∧ Spec.ShapeWF A) ∧
      Nat.card {a : A // Spec.CFPos a} = (k + 1) / 2 ∧
      Nat.card {a : A // Spec.CFNeg a} = (k + 1) / 2 ∧
      ¬ Spec.CFEllSgn A ∧ ∃ b : A, Spec.CFEllNum b := by
  rw [wfcF, Formula.realize_inf, Formula.realize_inf, Formula.realize_inf, realize_wfSentF,
    realize_cntF, realize_cntF, realize_ellPosF]
  exact Iff.rfl

end Realize

end CF.Sys
