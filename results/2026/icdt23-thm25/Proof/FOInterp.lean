import Proof.FOBasic

/-!
# The first-order interpretation

`interp gS` builds, from an ordered alternating machine, the structure encoding the
full-ded; `gS` is the sentence guarding the goal atom. The relations of the output are read
through the intended predicates of `Proof.FOBasic` (`lhs_iff`, `arg_iff`, …).
-/

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure ATMSpace

set_option linter.unusedSectionVars false

section Formulas

/-- The coordinates of the `i`-th argument. -/
def co {n : ℕ} (i : Fin n) : Fin 4 → Fin n × Fin 4 := fun d => (i, d)

variable (gS : tmaOrd.Sentence)

/-- The domain formulas. -/
noncomputable def domF : OT → tmaOrd.Formula (Fin 4)
  | .atm a => rowF gS a id ⊓ canonF a.k id
  | .pos a (.fix k) => propF (k.val < a.pred.nFix) ⊓ (rowF gS a id ⊓ canonF a.k id)
  | .pos a .cell => propF (a.pred = .W) ⊓ (rowF gS a id ⊓ canonF (a.k + 1) id)
  | .bp b => nameRowF b id ⊓ canonF b.k id

/-- `lhsAtom`. -/
noncomputable def lhsF : OT → tmaOrd.Formula (Fin 1 × Fin 4)
  | .atm a => propF (a.rhs = false)
  | _ => ⊥

/-- `rhsAtom`. -/
noncomputable def rhsF : OT → tmaOrd.Formula (Fin 1 × Fin 4)
  | .atm a => propF (a.rhs = true)
  | _ => ⊥

/-- `arg`. -/
noncomputable def argF : OT → OT → tmaOrd.Formula (Fin 2 × Fin 4)
  | .atm a, .pos a' _ => propF (a = a') ⊓ agreeF a.k (co 0) (co 1)
  | _, _ => ⊥

/-- `isVar`. -/
noncomputable def isVarF : OT → tmaOrd.Formula (Fin 1 × Fin 4)
  | .pos a j => propF ((colOf a j).isVar = true)
  | _ => ⊥

/-- `bitPos`. -/
noncomputable def bitPosF : OT → tmaOrd.Formula (Fin 1 × Fin 4)
  | .bp _ => ⊤
  | _ => ⊥

/-- `bit`. -/
noncomputable def bitF : OT → OT → tmaOrd.Formula (Fin 2 × Fin 4)
  | .atm a, .bp b => propF (b = .pred a.pred) ⊓ nameF s0 (co 0) (co 1)
  | .pos a j, .bp b => propF (b = (colOf a j).b) ⊓ nameF (colOf a j).src (co 0) (co 1)
  | _, _ => ⊥

/-- The order of argument positions. -/
noncomputable def posLtF (a : AT) : PJ → PJ → tmaOrd.Formula (Fin 2 × Fin 4)
  | .fix k, .fix k' => propF (k < k')
  | .fix _, .cell => ⊤
  | .cell, .fix _ => ⊥
  | .cell, .cell => DescriptiveComplexity.ltF (0, a.cellIdx) (1, a.cellIdx)

/-- `lt`. -/
noncomputable def ltOF : OT → OT → tmaOrd.Formula (Fin 2 × Fin 4)
  | .bp b, .bp b' => propF (code b < code b') ⊔ (propF (b = b') ⊓ lexF (co 0) (co 1))
  | .pos a j, .pos a' j' => propF (a = a') ⊓ (agreeF a.k (co 0) (co 1) ⊓ posLtF a j j')
  | _, _ => ⊥

/-- The interpretation. -/
noncomputable def interp : RelFOInterpretation tmaOrd Spec.L OT 4 where
  relFormula := fun {n} R ts => match n, R with
    | _, .lhsAtom => lhsF (ts 0)
    | _, .rhsAtom => rhsF (ts 0)
    | _, .arg => argF (ts 0) (ts 1)
    | _, .isVar => isVarF (ts 0)
    | _, .bitPos => bitPosF (ts 0)
    | _, .bit => bitF (ts 0) (ts 1)
    | _, .lt => ltOF (ts 0) (ts 1)
  domFormula := domF gS

end Formulas

section Read

variable {A : Type} [(Language.turingAlt 2).Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
variable (gS : tmaOrd.Sentence)

/-- The machine. -/
abbrev Mc (A : Type) [(Language.turingAlt 2).Structure A] : ATMData A := atmData 2 A

theorem realize_domF (t : OT) (c : Fin 4 → A) :
    (domF gS t).Realize c ↔ DomS (Mc A) (mn A) (A ⊨ gS) t c := by
  cases t with
  | atm a => simp [domF, DomS, ValidAtom, realize_rowF, realize_canonF]
  | pos a j =>
    cases j <;> simp [domF, DomS, ValidAtom, realize_rowF, realize_canonF, realize_propF]
  | bp b => simp [domF, DomS, ValidName, realize_nameRowF, realize_canonF]

/-- The output structure. -/
abbrev B (A : Type) [(Language.turingAlt 2).Structure A] [LinearOrder A] (gS : tmaOrd.Sentence) :
    Type := (interp gS).MapRel A

theorem dom_of (x : B A gS) : DomS (Mc A) (mn A) (A ⊨ gS) x.1.1 x.1.2 :=
  (realize_domF gS x.1.1 x.1.2).mp x.2

/-- An element from a tag and coordinates in the domain. -/
def mkB (t : OT) (c : Fin 4 → A) (h : DomS (Mc A) (mn A) (A ⊨ gS) t c) : B A gS :=
  ⟨(t, c), (realize_domF gS t c).mpr h⟩

theorem lhs_iff (x : B A gS) : Spec.LhsAtom x ↔ LhsS x.1.1 := by
  unfold Spec.LhsAtom
  rw [RelFOInterpretation.relMap_mapRel]
  change (lhsF (x.1.1)).Realize _ ↔ _
  obtain ⟨⟨t, c⟩, _⟩ := x
  cases t <;> simp [lhsF, LhsS, realize_propF]

theorem rhs_iff (x : B A gS) : Spec.RhsAtom x ↔ RhsS x.1.1 := by
  unfold Spec.RhsAtom
  rw [RelFOInterpretation.relMap_mapRel]
  change (rhsF (x.1.1)).Realize _ ↔ _
  obtain ⟨⟨t, c⟩, _⟩ := x
  cases t <;> simp [rhsF, RhsS, realize_propF]

theorem isVar_iff (x : B A gS) : Spec.IsVar x ↔ IsVarS x.1.1 := by
  unfold Spec.IsVar
  rw [RelFOInterpretation.relMap_mapRel]
  change (isVarF (x.1.1)).Realize _ ↔ _
  obtain ⟨⟨t, c⟩, _⟩ := x
  cases t <;> simp [isVarF, IsVarS, realize_propF]

theorem bitPos_iff (x : B A gS) : Spec.BitPos x ↔ BitPosS x.1.1 := by
  unfold Spec.BitPos
  rw [RelFOInterpretation.relMap_mapRel]
  change (bitPosF (x.1.1)).Realize _ ↔ _
  obtain ⟨⟨t, c⟩, _⟩ := x
  cases t <;> simp [bitPosF, BitPosS]

theorem realize_argF (t t' : OT) (v : Fin 2 × Fin 4 → A) :
    (argF t t').Realize v ↔ ArgS t (v ∘ co 0) t' (v ∘ co 1) := by
  cases t <;> cases t' <;> simp [argF, ArgS, realize_propF, realize_agreeF]

theorem realize_bitF (t t' : OT) (v : Fin 2 × Fin 4 → A) :
    (bitF t t').Realize v ↔ BitS (mn A) t (v ∘ co 0) t' (v ∘ co 1) := by
  cases t <;> cases t' <;> simp [bitF, BitS, realize_propF, realize_nameF]

theorem realize_posLtF (a : AT) (j j' : PJ) (v : Fin 2 × Fin 4 → A) :
    (posLtF a j j').Realize v ↔ PosLt a j (v ∘ co 0) j' (v ∘ co 1) := by
  cases j <;> cases j' <;> simp [posLtF, PosLt, realize_propF, co]

theorem realize_ltOF (t t' : OT) (v : Fin 2 × Fin 4 → A) :
    (ltOF t t').Realize v ↔ LtS t (v ∘ co 0) t' (v ∘ co 1) := by
  cases t <;> cases t' <;> simp [ltOF, LtS, realize_propF, realize_agreeF, realize_lexF,
    realize_posLtF]

theorem arg_iff (x y : B A gS) : Spec.Arg x y ↔ ArgS x.1.1 x.1.2 y.1.1 y.1.2 := by
  unfold Spec.Arg
  rw [RelFOInterpretation.relMap_mapRel]
  change (argF (x.1.1) (y.1.1)).Realize (fun p => (![x, y] p.1).1.2 p.2) ↔ _
  rw [realize_argF]
  exact Iff.rfl

theorem bit_iff (x y : B A gS) : Spec.Bit x y ↔ BitS (mn A) x.1.1 x.1.2 y.1.1 y.1.2 := by
  unfold Spec.Bit
  rw [RelFOInterpretation.relMap_mapRel]
  change (bitF (x.1.1) (y.1.1)).Realize (fun p => (![x, y] p.1).1.2 p.2) ↔ _
  rw [realize_bitF]
  exact Iff.rfl

theorem lt_iff (x y : B A gS) : Spec.Lt x y ↔ LtS x.1.1 x.1.2 y.1.1 y.1.2 := by
  unfold Spec.Lt
  rw [RelFOInterpretation.relMap_mapRel]
  change (ltOF (x.1.1) (y.1.1)).Realize (fun p => (![x, y] p.1).1.2 p.2) ↔ _
  rw [realize_ltOF]
  exact Iff.rfl

end Read

end Proof
