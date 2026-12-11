import Spec

/-!
# Element-level reading of program structures

Basic predicates on an `fcProgram`-structure, and the well-formedness conditions of
`Spec.wfSentence` stated as a Lean record.
-/

open FirstOrder Language Structure

namespace FCProof

variable {A : Type} [Language.fcProgram.Structure A]

/-- The order of the encoding. -/
def Lt (a b : A) : Prop := RelMap fcpLt ![a, b]
def IsVar (a : A) : Prop := RelMap fcpVar ![a]
def IsSym (a : A) : Prop := RelMap fcpSym ![a]
def IsBitPos (a : A) : Prop := RelMap fcpBitPos ![a]
def IsDecl (a : A) : Prop := RelMap fcpDecl ![a]
def IsUnit (a : A) : Prop := RelMap fcpUnit ![a]
def IsRule (a : A) : Prop := RelMap fcpRule ![a]
def IsEqAtom (a : A) : Prop := RelMap fcpEqAtom ![a]
def IsRelAtom (a : A) : Prop := RelMap fcpRelAtom ![a]
def IsPos (a : A) : Prop := RelMap fcpPos ![a]
def IsUniv (a : A) : Prop := RelMap fcpUniv ![a]
def IsAns (a : A) : Prop := RelMap fcpAns ![a]
def Bit (a b : A) : Prop := RelMap fcpBit ![a, b]
def DeclSym (a b : A) : Prop := RelMap fcpDeclSym ![a, b]
def UnitOf (a b : A) : Prop := RelMap fcpUnitOf ![a, b]
def HeadSym (a b : A) : Prop := RelMap fcpHeadSym ![a, b]
def InBody (a b : A) : Prop := RelMap fcpInBody ![a, b]
def EqLhs (a b : A) : Prop := RelMap fcpEqLhs ![a, b]
def AtomSym (a b : A) : Prop := RelMap fcpAtomSym ![a, b]
def PosOf (a b : A) : Prop := RelMap fcpPosOf ![a, b]
def PosVar (a b : A) : Prop := RelMap fcpPosVar ![a, b]

variable (A) in
/-- The well-formedness conditions, as a record. -/
structure WF : Prop where
  irrefl : ∀ a : A, ¬ Lt a a
  trans : ∀ a b c : A, Lt a b → Lt b c → Lt a c
  total : ∀ a b : A, a = b ∨ Lt a b ∨ Lt b a
  sorts_ex : ∀ a : A, ∃ i : Fin 9, RelMap (Spec.sortRel i) ![a]
  sorts_uniq : ∀ a : A, ∀ i j : Fin 9, i < j →
    ¬(RelMap (Spec.sortRel i) ![a] ∧ RelMap (Spec.sortRel j) ![a])
  univ_ex : ∃ x : A, IsUniv x ∧ ∀ y, IsUniv y → y = x
  univ_var : ∀ x : A, IsUniv x → IsVar x
  ans_ex : ∃ x : A, IsAns x ∧ ∀ y, IsAns y → y = x
  ans_sym : ∀ x : A, IsAns x → IsSym x
  typ_bit : ∀ x y : A, Bit x y → (IsVar x ∨ IsSym x) ∧ IsBitPos y
  typ_declSym : ∀ x y : A, DeclSym x y → IsDecl x ∧ IsSym y
  typ_unitOf : ∀ x y : A, UnitOf x y → IsUnit x ∧ (IsDecl y ∨ IsPos y)
  typ_headSym : ∀ x y : A, HeadSym x y → IsRule x ∧ IsSym y
  typ_inBody : ∀ x y : A, InBody x y → (IsEqAtom x ∨ IsRelAtom x) ∧ IsRule y
  typ_eqLhs : ∀ x y : A, EqLhs x y → IsEqAtom x ∧ IsVar y
  typ_atomSym : ∀ x y : A, AtomSym x y → IsRelAtom x ∧ IsSym y
  typ_posOf : ∀ x y : A, PosOf x y → IsPos x ∧ (IsRule y ∨ IsEqAtom y ∨ IsRelAtom y)
  typ_posVar : ∀ x y : A, PosVar x y → IsPos x ∧ IsVar y
  fun_declSym : ∀ x : A, IsDecl x → ∃ y, DeclSym x y ∧ ∀ z, DeclSym x z → z = y
  fun_unitOf : ∀ x : A, IsUnit x → ∃ y, UnitOf x y ∧ ∀ z, UnitOf x z → z = y
  fun_headSym : ∀ x : A, IsRule x → ∃ y, HeadSym x y ∧ ∀ z, HeadSym x z → z = y
  fun_inBody : ∀ x : A, IsEqAtom x ∨ IsRelAtom x → ∃ y, InBody x y ∧ ∀ z, InBody x z → z = y
  fun_eqLhs : ∀ x : A, IsEqAtom x → ∃ y, EqLhs x y ∧ ∀ z, EqLhs x z → z = y
  fun_atomSym : ∀ x : A, IsRelAtom x → ∃ y, AtomSym x y ∧ ∀ z, AtomSym x z → z = y
  fun_posOf : ∀ x : A, IsPos x → ∃ y, PosOf x y ∧ ∀ z, PosOf x z → z = y
  pos_var : ∀ p o : A, PosOf p o → IsRule o ∨ IsRelAtom o → ∃ v, PosVar p v
  pos_uniq : ∀ p v v' : A, PosVar p v → PosVar p v' → v = v'
  unit_eq : ∀ p e o : A, UnitOf e p → PosOf p o → IsEqAtom o
  unit_novar : ∀ p e v : A, UnitOf e p → ¬ PosVar p v
  names : ∀ x y : A, (IsVar x ∧ IsVar y) ∨ (IsSym x ∧ IsSym y) → x ≠ y →
    ∃ b, ¬ (Bit x b ↔ Bit y b)

section Realize

set_option linter.unusedSimpArgs false

theorem realize_wfOrder :
    A ⊨ Spec.wfOrder ↔ (∀ a : A, ¬ Lt a a) ∧ (∀ a b c : A, Lt a b → Lt b c → Lt a c) ∧
      (∀ a b : A, a = b ∨ Lt a b ∨ Lt b a) := by
  simp [Spec.wfOrder, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr,
    Fin.cons_zero, Lt]

theorem realize_wfSorts :
    A ⊨ Spec.wfSorts ↔ (∀ a : A, (∃ i : Fin 9, RelMap (Spec.sortRel i) ![a]) ∧
      ∀ i j : Fin 9, i < j → ¬(RelMap (Spec.sortRel i) ![a] ∧ RelMap (Spec.sortRel j) ![a])) := by
  simp [Spec.wfSorts, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr,
    Fin.cons_zero]

theorem realize_wfMarks :
    A ⊨ Spec.wfMarks ↔ (∃ x : A, IsUniv x ∧ ∀ y, IsUniv y → y = x) ∧
      (∀ x : A, IsUniv x → IsVar x) ∧ (∃ x : A, IsAns x ∧ ∀ y, IsAns y → y = x) ∧
      (∀ x : A, IsAns x → IsSym x) := by
  simp [Spec.wfMarks, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr,
    Fin.cons_zero, IsUniv, IsVar, IsAns, IsSym]

theorem realize_wfTyping :
    A ⊨ Spec.wfTyping ↔
      (∀ x y : A, Bit x y → (IsVar x ∨ IsSym x) ∧ IsBitPos y) ∧
      (∀ x y : A, DeclSym x y → IsDecl x ∧ IsSym y) ∧
      (∀ x y : A, UnitOf x y → IsUnit x ∧ (IsDecl y ∨ IsPos y)) ∧
      (∀ x y : A, HeadSym x y → IsRule x ∧ IsSym y) ∧
      (∀ x y : A, InBody x y → (IsEqAtom x ∨ IsRelAtom x) ∧ IsRule y) ∧
      (∀ x y : A, EqLhs x y → IsEqAtom x ∧ IsVar y) ∧
      (∀ x y : A, AtomSym x y → IsRelAtom x ∧ IsSym y) ∧
      (∀ x y : A, PosOf x y → IsPos x ∧ (IsRule y ∨ IsEqAtom y ∨ IsRelAtom y)) ∧
      (∀ x y : A, PosVar x y → IsPos x ∧ IsVar y) := by
  simp [Spec.wfTyping, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr,
    Fin.cons_zero, IsUniv, IsVar, IsAns, IsSym, Bit, IsBitPos, DeclSym, IsDecl, UnitOf,
    IsUnit, IsPos, HeadSym, IsRule, InBody, IsEqAtom, IsRelAtom, EqLhs, AtomSym, PosOf, PosVar]

theorem realize_wfFunctional :
    A ⊨ Spec.wfFunctional ↔
      (∀ x : A, IsDecl x → ∃ y, DeclSym x y ∧ ∀ z, DeclSym x z → z = y) ∧
      (∀ x : A, IsUnit x → ∃ y, UnitOf x y ∧ ∀ z, UnitOf x z → z = y) ∧
      (∀ x : A, IsRule x → ∃ y, HeadSym x y ∧ ∀ z, HeadSym x z → z = y) ∧
      (∀ x : A, IsEqAtom x ∨ IsRelAtom x → ∃ y, InBody x y ∧ ∀ z, InBody x z → z = y) ∧
      (∀ x : A, IsEqAtom x → ∃ y, EqLhs x y ∧ ∀ z, EqLhs x z → z = y) ∧
      (∀ x : A, IsRelAtom x → ∃ y, AtomSym x y ∧ ∀ z, AtomSym x z → z = y) ∧
      (∀ x : A, IsPos x → ∃ y, PosOf x y ∧ ∀ z, PosOf x z → z = y) := by
  simp [Spec.wfFunctional, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr,
    Fin.cons_zero, IsUniv, IsVar, IsAns, IsSym, Bit, IsBitPos, DeclSym, IsDecl, UnitOf,
    IsUnit, IsPos, HeadSym, IsRule, InBody, IsEqAtom, IsRelAtom, EqLhs, AtomSym, PosOf, PosVar]

theorem realize_wfPositions :
    A ⊨ Spec.wfPositions ↔
      (∀ p o : A, PosOf p o → IsRule o ∨ IsRelAtom o → ∃ v, PosVar p v) ∧
      (∀ p v v' : A, PosVar p v → PosVar p v' → v = v') ∧
      (∀ p e o : A, UnitOf e p → PosOf p o → IsEqAtom o) ∧
      (∀ p e v : A, UnitOf e p → ¬ PosVar p v) := by
  simp [Spec.wfPositions, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr,
    Fin.cons_zero, IsUniv, IsVar, IsAns, IsSym, Bit, IsBitPos, DeclSym, IsDecl, UnitOf,
    IsUnit, IsPos, HeadSym, IsRule, InBody, IsEqAtom, IsRelAtom, EqLhs, AtomSym, PosOf, PosVar]

theorem realize_wfNames :
    A ⊨ Spec.wfNames ↔
      (∀ x y : A, (IsVar x ∧ IsVar y) ∨ (IsSym x ∧ IsSym y) → x ≠ y →
        ∃ b, ¬ (Bit x b ↔ Bit y b)) := by
  simp [Spec.wfNames, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr,
    Fin.cons_zero, IsUniv, IsVar, IsAns, IsSym, Bit, IsBitPos, DeclSym, IsDecl, UnitOf,
    IsUnit, IsPos, HeadSym, IsRule, InBody, IsEqAtom, IsRelAtom, EqLhs, AtomSym, PosOf, PosVar]

theorem realize_wfSentence (q : Problem.Param) : A ⊨ Spec.wfSentence q ↔ WF A := by
  have e : A ⊨ Spec.wfSentence q ↔ (A ⊨ Spec.wfOrder) ∧ (A ⊨ Spec.wfSorts) ∧
      (A ⊨ Spec.wfMarks) ∧ (A ⊨ Spec.wfTyping) ∧ (A ⊨ Spec.wfFunctional) ∧
      (A ⊨ Spec.wfPositions) ∧ (A ⊨ Spec.wfNames) := by
    simp only [Spec.wfSentence, Sentence.Realize, Formula.realize_inf, and_assoc]
  rw [e, realize_wfOrder, realize_wfSorts, realize_wfMarks, realize_wfTyping,
    realize_wfFunctional, realize_wfPositions, realize_wfNames]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, ⟨h5, h6, h7, h8⟩, ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩,
      ⟨f1, f2, f3, f4, f5, f6, f7⟩, ⟨p1, p2, p3, p4⟩, n1⟩
    exact ⟨h1, h2, h3, fun a => (h4 a).1, fun a => (h4 a).2, h5, h6, h7, h8,
      t1, t2, t3, t4, t5, t6, t7, t8, t9, f1, f2, f3, f4, f5, f6, f7, p1, p2, p3, p4, n1⟩
  · intro h
    exact ⟨⟨h.irrefl, h.trans, h.total⟩, fun a => ⟨h.sorts_ex a, h.sorts_uniq a⟩,
      ⟨h.univ_ex, h.univ_var, h.ans_ex, h.ans_sym⟩,
      ⟨h.typ_bit, h.typ_declSym, h.typ_unitOf, h.typ_headSym, h.typ_inBody, h.typ_eqLhs,
        h.typ_atomSym, h.typ_posOf, h.typ_posVar⟩,
      ⟨h.fun_declSym, h.fun_unitOf, h.fun_headSym, h.fun_inBody, h.fun_eqLhs, h.fun_atomSym,
        h.fun_posOf⟩, ⟨h.pos_var, h.pos_uniq, h.unit_eq, h.unit_novar⟩, h.names⟩

end Realize

end FCProof
