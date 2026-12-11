import Proof.HBool
import DescriptiveComplexity.OrderWalk

/-!
# Hardness: the first-order interpretation

The relativized ordered interpretation of dimension `3` building the program structure
`Out A` from a QSAT instance `A`: its universe and relations are defined by first-order
formulas over the ordered expansion of the instance.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option maxHeartbeats 2000000

open FirstOrder Language Structure DescriptiveComplexity

namespace FCProof

open Tag LinkR Classical

/-- The input vocabulary, with the order. -/
abbrev L0 : FirstOrder.Language.{0, 0} := Language.qsat.sum Language.order

abbrev qvSym : L0.Relations 1 := Sum.inl qsIsVar
abbrev qallSym : L0.Relations 1 := Sum.inl qsAllVar
abbrev qclSym : L0.Relations 1 := Sum.inl qsIsClause
abbrev qposSym : L0.Relations 2 := Sum.inl qsPosIn
abbrev qnegSym : L0.Relations 2 := Sum.inl qsNegIn
abbrev qprecSym : L0.Relations 2 := Sum.inl qsPrefixLt

section Formulas

variable {α : Type}

noncomputable def qvF (x : α) : L0.Formula α := Relations.formula₁ qvSym (Term.var x)
noncomputable def qallF (x : α) : L0.Formula α :=
  Relations.formula₁ qallSym (Term.var x)
noncomputable def qclF (x : α) : L0.Formula α :=
  Relations.formula₁ qclSym (Term.var x)
noncomputable def qposF (c x : α) : L0.Formula α :=
  Relations.formula₂ qposSym (Term.var c) (Term.var x)
noncomputable def qnegF (c x : α) : L0.Formula α :=
  Relations.formula₂ qnegSym (Term.var c) (Term.var x)
noncomputable def qprecF (x y : α) : L0.Formula α :=
  Relations.formula₂ qprecSym (Term.var x) (Term.var y)
noncomputable def eqvF (x y : α) : L0.Formula α := Term.equal (Term.var x) (Term.var y)
noncomputable def mnF (x : α) : L0.Formula α := minF (L := Language.qsat) x
noncomputable def ltvF (x y : α) : L0.Formula α := ltF (L := Language.qsat) x y

noncomputable def wfqF : L0.Formula α :=
  fo% (∀ x y, (qprecF)⟨x, y⟩ → (qvF)⟨x⟩ ∧ (qvF)⟨y⟩) ∧ (∀ x, ¬ (qprecF)⟨x, x⟩) ∧
    (∀ x y z, (qprecF)⟨x, y⟩ → (qprecF)⟨y, z⟩ → (qprecF)⟨x, z⟩) ∧
    (∀ x y, (qvF)⟨x⟩ → (qvF)⟨y⟩ → ¬ x ≐ y → (qprecF)⟨x, y⟩ ∨ (qprecF)⟨y, x⟩)

noncomputable def firstVarF (x : α) : L0.Formula α :=
  fo%[x] (qvF)⟨x⟩ ∧ ∀ z, (qvF)⟨z⟩ → ¬ (qprecF)⟨z, x⟩
noncomputable def lastVarF (x : α) : L0.Formula α :=
  fo%[x] (qvF)⟨x⟩ ∧ ∀ z, (qvF)⟨z⟩ → ¬ (qprecF)⟨x, z⟩
noncomputable def nextVarF (x x' : α) : L0.Formula α :=
  fo%[x, x'] (qvF)⟨x'⟩ ∧ (qprecF)⟨x, x'⟩ ∧ ∀ z, (qvF)⟨z⟩ → (qprecF)⟨x, z⟩ → ¬ (qprecF)⟨z, x'⟩
noncomputable def noVarF : L0.Formula α := fo% ∀ z, ¬ (qvF)⟨z⟩

/-- The condition on the coordinates of a tag. -/
noncomputable def vcondF (f : Fin 3 → α) : Tag → L0.Formula α
  | tX => qvF (f 0)
  | tS => qvF (f 0)
  | tK => qclF (f 0)
  | tBX => qvF (f 0)
  | tBK => qclF (f 0)
  | tDS => qvF (f 0)
  | tDK => qclF (f 0)
  | tUM => qvF (f 0)
  | tUS => qvF (f 0) ⊓ qvF (f 1)
  | tUK => qclF (f 0) ⊓ qvF (f 1)
  | tRS => qvF (f 0)
  | tRL => qclF (f 0) ⊓ (qvF (f 1) ⊓ qposF (f 0) (f 1))
  | tRN => qclF (f 0) ⊓ (qvF (f 1) ⊓ qnegF (f 0) (f 1))
  | tE0 => qvF (f 0) ⊓ qallF (f 0)
  | tE1 => qvF (f 0) ⊓ qallF (f 0)
  | tXX => qvF (f 0)
  | tXM => qvF (f 0)
  | tLp => qclF (f 0) ⊓ (qvF (f 1) ⊓ qposF (f 0) (f 1))
  | tLn => qclF (f 0) ⊓ (qvF (f 1) ⊓ qnegF (f 0) (f 1))
  | tXL => (qclF (f 0) ⊓ (qvF (f 1) ⊓ qposF (f 0) (f 1))) ⊓ qvF (f 2)
  | tXN => (qclF (f 0) ⊓ (qvF (f 1) ⊓ qnegF (f 0) (f 1))) ⊓ qvF (f 2)
  | tN0 => qvF (f 0)
  | tN1 => qvF (f 0) ⊓ qallF (f 0)
  | tKA => qclF (f 0)
  | tPA1 => qvF (f 0)
  | tPN0 => qvF (f 0) ⊓ qvF (f 1)
  | tPN1 => (qvF (f 0) ⊓ qallF (f 0)) ⊓ qvF (f 1)
  | tPE1 => qvF (f 0) ⊓ qallF (f 0)
  | tPXX => qvF (f 0)
  | tPKA => qclF (f 0) ⊓ qvF (f 1)
  | tPXM => qvF (f 0)
  | tPLp => qclF (f 0) ⊓ (qvF (f 1) ⊓ qposF (f 0) (f 1))
  | tPXL => (qclF (f 0) ⊓ (qvF (f 1) ⊓ qposF (f 0) (f 1))) ⊓ qvF (f 2)
  | tPXN => (qclF (f 0) ⊓ (qvF (f 1) ⊓ qnegF (f 0) (f 1))) ⊓ qvF (f 2)
  | tHS => qvF (f 0) ⊓ qvF (f 1)
  | tHM => qvF (f 0)
  | tHL => (qclF (f 0) ⊓ (qvF (f 1) ⊓ qposF (f 0) (f 1))) ⊓ qvF (f 2)
  | tHN => (qclF (f 0) ⊓ (qvF (f 1) ⊓ qnegF (f 0) (f 1))) ⊓ qvF (f 2)
  | _ => ⊤

/-- The padding condition. -/
noncomputable def padF (f : Fin 3 → α) (t : Tag) : L0.Formula α :=
  Formula.iInf fun j : Fin 3 => if arT t ≤ j then mnF (f j) else ⊤

/-- The domain formula. -/
noncomputable def domF (t : Tag) : L0.Formula (Fin 3) :=
  ((if t = tU then ⊤ else wfqF) ⊓ vcondF id t) ⊓ padF id t

/-- A selected coordinate. -/
noncomputable def selF (f g : Fin 3 → α) : Option (Fin 3) → Fin 3 → L0.Formula α
  | some i, j => eqvF (g j) (f i)
  | none, j => mnF (g j)

/-- A link, from the coordinates `f` of the source to the coordinates `g` of the target. -/
noncomputable def linkF (R : LinkR) (f g : Fin 3 → α) (t t' : Tag) : L0.Formula α :=
  match lk R t with
  | some (u, s) => if u = t' then Formula.iInf fun j : Fin 3 => selF f g (s j) j else ⊥
  | none => ⊥

noncomputable def atomSymF (f g : Fin 3 → α) (t t' : Tag) : L0.Formula α :=
  linkF atomSym f g t t' ⊔
  ((if t = tA1 then
      ((if t' = tS then firstVarF (g 0) ⊓ padF g tS else ⊥) ⊔
       (if t' = tM then noVarF ⊓ padF g tM else ⊥))
    else ⊥) ⊔
   (if t = tN0 ∨ t = tN1 then
      ((if t' = tS then nextVarF (f 0) (g 0) ⊓ padF g tS else ⊥) ⊔
       (if t' = tM then lastVarF (f 0) ⊓ padF g tM else ⊥))
    else ⊥))

noncomputable def posVarF (f g : Fin 3 → α) (t t' : Tag) : L0.Formula α :=
  linkF posVar f g t t' ⊔
  ((if t = tPN0 then
      ((eqvF (f 0) (f 1) ⊓ ((if t' = tY0 then ⊤ else ⊥) ⊓ padF g tY0)) ⊔
       (∼(eqvF (f 0) (f 1)) ⊓ ((if t' = tX then ⊤ else ⊥) ⊓ (eqvF (g 0) (f 1) ⊓ padF g tX))))
    else ⊥) ⊔
   (if t = tPN1 then
      ((eqvF (f 0) (f 1) ⊓ ((if t' = tY1 then ⊤ else ⊥) ⊓ padF g tY1)) ⊔
       (∼(eqvF (f 0) (f 1)) ⊓ ((if t' = tX then ⊤ else ⊥) ⊓ (eqvF (g 0) (f 1) ⊓ padF g tX))))
    else ⊥))

noncomputable def ltTF (f g : Fin 3 → α) (t t' : Tag) : L0.Formula α :=
  if t.ctorIdx < t'.ctorIdx then ⊤ else if t = t' then
    ltvF (f 0) (g 0) ⊔ (eqvF (f 0) (g 0) ⊓ (ltvF (f 1) (g 1) ⊔
      (eqvF (f 1) (g 1) ⊓ ltvF (f 2) (g 2))))
  else ⊥

/-- The coordinates of the `i`-th argument. -/
def cd {n : ℕ} (i : Fin n) : Fin 3 → Fin n × Fin 3 := fun j => (i, j)

/-- The defining formulas of the relations. -/
noncomputable def relF : ∀ {n : ℕ}, fcProgramRel n → (Fin n → Tag) → L0.Formula (Fin n × Fin 3)
  | _, .lt, t => ltTF (cd 0) (cd 1) (t 0) (t 1)
  | _, .var, t => if sortT (t 0) = 0 then ⊤ else ⊥
  | _, .sym, t => if sortT (t 0) = 1 then ⊤ else ⊥
  | _, .bitPos, t => if sortT (t 0) = 2 then ⊤ else ⊥
  | _, .decl, t => if sortT (t 0) = 3 then ⊤ else ⊥
  | _, .unit, t => if sortT (t 0) = 4 then ⊤ else ⊥
  | _, .rule, t => if sortT (t 0) = 5 then ⊤ else ⊥
  | _, .eqAtom, t => if sortT (t 0) = 6 then ⊤ else ⊥
  | _, .relAtom, t => if sortT (t 0) = 7 then ⊤ else ⊥
  | _, .pos, t => if sortT (t 0) = 8 then ⊤ else ⊥
  | _, .univ, t => if t 0 = tU then ⊤ else ⊥
  | _, .ans, t => if t 0 = tAns then ⊤ else ⊥
  | _, .bit, t => linkF bit (cd 0) (cd 1) (t 0) (t 1)
  | _, .declSym, t => linkF declSym (cd 0) (cd 1) (t 0) (t 1)
  | _, .unitOf, t => linkF unitOf (cd 0) (cd 1) (t 0) (t 1)
  | _, .headSym, t => linkF headSym (cd 0) (cd 1) (t 0) (t 1)
  | _, .inBody, t => linkF inBody (cd 0) (cd 1) (t 0) (t 1)
  | _, .eqLhs, t => linkF eqLhs (cd 0) (cd 1) (t 0) (t 1)
  | _, .atomSym, t => atomSymF (cd 0) (cd 1) (t 0) (t 1)
  | _, .posOf, t => linkF posOf (cd 0) (cd 1) (t 0) (t 1)
  | _, .posVar, t => posVarF (cd 0) (cd 1) (t 0) (t 1)

end Formulas

/-- **The interpretation.** -/
noncomputable def qInterp : RelFOInterpretation L0 Language.fcProgram Tag 3 where
  relFormula {_} R := relF R
  domFormula := domF

end FCProof

namespace FCProof

open Tag LinkR Classical

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
  {α : Type} (v : α → A)

theorem realize_qvF (x : α) : (qvF x).Realize v ↔ IsQVar (v x) := by
  unfold qvF; rw [Formula.realize_rel₁]; rfl
theorem realize_qallF (x : α) : (qallF x).Realize v ↔ IsQAll (v x) := by
  unfold qallF; rw [Formula.realize_rel₁]; rfl
theorem realize_qclF (x : α) : (qclF x).Realize v ↔ IsCl (v x) := by
  unfold qclF; rw [Formula.realize_rel₁]; rfl
theorem realize_qposF (c x : α) : (qposF c x).Realize v ↔ PosIn (v c) (v x) := by
  unfold qposF; rw [Formula.realize_rel₂]; rfl
theorem realize_qnegF (c x : α) : (qnegF c x).Realize v ↔ NegIn (v c) (v x) := by
  unfold qnegF; rw [Formula.realize_rel₂]; rfl
theorem realize_qprecF (x y : α) : (qprecF x y).Realize v ↔ QPrec (v x) (v y) := by
  unfold qprecF; rw [Formula.realize_rel₂]; rfl
theorem realize_eqvF (x y : α) : (eqvF x y).Realize v ↔ v x = v y := by
  simp only [eqvF, Formula.realize_equal, Term.realize_var]
theorem realize_mnF (x : α) : (mnF x).Realize v ↔ v x = mn A := by
  rw [mnF, realize_minF, eq_mn_iff]
theorem realize_ltvF (x y : α) : (ltvF x y).Realize v ↔ v x < v y := by
  rw [ltvF, realize_ltF]

@[simp] theorem cons_two_h {β : Type} {m : ℕ} (a b c : β) (f : Fin m → β) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin (m + 3) → β) 2 = c := rfl

theorem realize_wfqF : (wfqF (α := α)).Realize v ↔ QsatWf A := by
  simp only [wfqF, Formula.realize_iAlls, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_not, Formula.realize_sup, Formula.realize_equal, Term.realize_var,
    realize_qprecF, realize_qvF, Sum.elim_inr, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.cons_zero, Fin.cons_one, Fin.cons_succ, cons_two_h]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩

theorem realize_firstVarF (x : α) : (firstVarF x).Realize v ↔ FirstVar (v x) := by
  simp only [firstVarF, Formula.realize_iAlls, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_not, realize_qprecF, realize_qvF, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, FirstVar]
theorem realize_lastVarF (x : α) : (lastVarF x).Realize v ↔ LastVar (v x) := by
  simp only [lastVarF, Formula.realize_iAlls, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_not, realize_qprecF, realize_qvF, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, LastVar]
theorem realize_nextVarF (x x' : α) : (nextVarF x x').Realize v ↔ NextVar (v x) (v x') := by
  simp only [nextVarF, Formula.realize_iAlls, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_not, realize_qprecF, realize_qvF, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, NextVar]
theorem realize_noVarF : (noVarF (α := α)).Realize v ↔ NoVar A := by
  simp only [noVarF, Formula.realize_iAlls, Formula.realize_not, realize_qvF, Sum.elim_inr,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, NoVar]

theorem realize_vcondF (f : Fin 3 → α) (t : Tag) : (vcondF f t).Realize v ↔ vcond t (v ∘ f) := by
  cases t <;> simp [vcondF, vcond, realize_qvF, realize_qclF, realize_qposF, realize_qnegF,
    realize_qallF, Formula.realize_inf]

theorem realize_padF (f : Fin 3 → α) (t : Tag) : (padF f t).Realize v ↔ Pad t (v ∘ f) := by
  simp only [padF, Formula.realize_iInf, Pad, Function.comp_apply]
  refine forall_congr' fun j => ?_
  by_cases h : arT t ≤ j
  · simp only [h, if_true, realize_mnF, true_imp_iff]
  · simp only [h, if_false, Formula.realize_top, false_imp_iff]

theorem realize_domF (t : Tag) (c : Fin 3 → A) : (domF t).Realize c ↔ DomL t c := by
  simp only [domF, Formula.realize_inf, realize_vcondF, realize_padF, Function.comp_id, DomL]
  by_cases h : t = tU
  · simp [h]
  · simp only [h, if_false, realize_wfqF, false_or, and_assoc]

theorem realize_linkF (R : LinkR) (f g : Fin 3 → α) (t t' : Tag) :
    (linkF R f g t t').Realize v ↔ LinkL R (t, v ∘ f) (t', v ∘ g) := by
  unfold linkF LinkL
  cases h : lk R t with
  | none => simp
  | some p =>
    obtain ⟨u, s⟩ := p
    by_cases hu : u = t'
    · subst hu
      simp only [if_true, Formula.realize_iInf, Option.some.injEq, Prod.mk.injEq, true_and,
        exists_eq_left']
      rw [← selOK_iff]
      refine forall_congr' fun j => ?_
      cases hs : s j <;> simp [selF, hs, SelOK, realize_eqvF, realize_mnF]
    · simp [hu]

theorem realize_atomSymF (f g : Fin 3 → α) (t t' : Tag) :
    (atomSymF f g t t').Realize v ↔ AtomSymL (t, v ∘ f) (t', v ∘ g) := by
  unfold atomSymF AtomSymL
  rw [Formula.realize_sup, realize_linkF]
  refine or_congr Iff.rfl ?_
  rw [Formula.realize_sup]
  refine or_congr ?_ ?_
  · by_cases h : t = tA1
    · simp only [h, if_true, Formula.realize_sup, true_and]
      refine or_congr ?_ ?_
      · by_cases h' : t' = tS
        · simp [h', Formula.realize_inf, realize_firstVarF, realize_padF]
        · simp [h']
      · by_cases h' : t' = tM
        · simp [h', Formula.realize_inf, realize_noVarF, realize_padF]
        · simp [h']
    · simp [h]
  · by_cases h : t = tN0 ∨ t = tN1
    · simp only [h, if_true, Formula.realize_sup, true_and]
      refine or_congr ?_ ?_
      · by_cases h' : t' = tS
        · simp [h', Formula.realize_inf, realize_nextVarF, realize_padF]
        · simp [h']
      · by_cases h' : t' = tM
        · simp [h', Formula.realize_inf, realize_lastVarF, realize_padF]
        · simp [h']
    · simp only [h, if_false, Formula.realize_bot, false_and]

theorem realize_posVarF (f g : Fin 3 → α) (t t' : Tag) :
    (posVarF f g t t').Realize v ↔ PosVarL (t, v ∘ f) (t', v ∘ g) := by
  unfold posVarF PosVarL
  rw [Formula.realize_sup, realize_linkF]
  refine or_congr Iff.rfl ?_
  rw [Formula.realize_sup]
  refine or_congr ?_ ?_
  · by_cases h : t = tPN0
    · simp only [h, if_true, true_and, Formula.realize_sup, Formula.realize_inf,
        Formula.realize_not, realize_eqvF, realize_padF, Function.comp_apply]
      refine or_congr ?_ ?_
      · by_cases h' : t' = tY0 <;> simp [h']
      · by_cases h' : t' = tX <;> simp [h']
    · simp [h]
  · by_cases h : t = tPN1
    · simp only [h, if_true, true_and, Formula.realize_sup, Formula.realize_inf,
        Formula.realize_not, realize_eqvF, realize_padF, Function.comp_apply]
      refine or_congr ?_ ?_
      · by_cases h' : t' = tY1 <;> simp [h']
      · by_cases h' : t' = tX <;> simp [h']
    · simp [h]

theorem realize_ltTF (f g : Fin 3 → α) (t t' : Tag) :
    (ltTF f g t t').Realize v ↔ LtL (t, v ∘ f) (t', v ∘ g) := by
  unfold ltTF LtL
  by_cases h : t.ctorIdx < t'.ctorIdx
  · simp [h]
  · by_cases h' : t = t'
    · subst h'
      simp [Formula.realize_sup, Formula.realize_inf, realize_ltvF, realize_eqvF]
    · simp only [h, h', if_false, Formula.realize_bot, false_or, false_and]

end FCProof

namespace FCProof

open Tag LinkR Classical

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem realize_relF {n : ℕ} (R : fcProgramRel n) (t : Fin n → Tag) (v : Fin n × Fin 3 → A) :
    (relF R t).Realize v ↔ relL R (fun i => (t i, fun j => v (i, j))) := by
  cases R <;> simp only [relF, relL]
  all_goals first
    | (split <;> simp_all)
    | exact realize_linkF v _ _ _ _ _
    | exact realize_atomSymF v _ _ _ _
    | exact realize_posVarF v _ _ _ _
    | exact realize_ltTF v _ _ _ _

/-- The interpreted structure is the constructed one. -/
noncomputable def qEquiv : qInterp.MapRel A ≃[Language.fcProgram] Out A where
  toFun x := ⟨x.1, (realize_domF x.1.1 x.1.2).mp x.2⟩
  invFun y := ⟨y.1, (realize_domF y.1.1 y.1.2).mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_fun' f := isEmptyElim f
  map_rel' {n} R xs := by
    rw [RelFOInterpretation.relMap_mapRel]
    change relL R _ ↔ _
    exact (realize_relF (A := A) R (fun i => (xs i).1.1) (fun p => (xs p.1).1.2 p.2)).symm

end FCProof
