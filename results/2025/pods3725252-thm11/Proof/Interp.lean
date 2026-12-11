import Proof.Nice
import Proof.Chain
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Relativized

/-!
# The interpretation of Section 3

A relativized, ordered, 4-dimensional first-order interpretation producing, from a
CNF formula `A` (a `Language.sat`-structure with a linear order), the encoding of
the instance `MCS(A)` of the paper (in the form of `Proof.Concrete`): the
variables are all the elements of `A`, the clauses its clause elements.

The output elements, by tag (the unused coordinates are the minimum `m` of `A`):

* `inst`: the instance element (present only on nice inputs);
* `s0`: the string `S₀`; `s0p p` at `a`: its position carrying the literal `(a, p)`;
* `cl` at `c`: the string of the clause `c`; `cll p` at `(c, a)`: its position
  carrying the literal `(a, p)` of `c`; `clr p` at `(c, b, a)`: the position
  carrying `(a, p)` in the copy of `R` of the block of `b` (`b ≠ m`);
* `z` at `i`: the string `Z_i`; `zp p` at `(i, a)`, `a ≠ i`: its positions;
* `s0d p q`, `clld p q`, `clrd p q`, `zd p q`: the binary digits of the symbol of
  the position of the same name, indexed by a literal `(a'', q)` lexicographically
  at most the literal `(a, p)` of the position, so that the symbol of `(a, p)` is
  the all-ones number with `2 · rank a + p + 1` digits.
-/

namespace AMProof

open FirstOrder Language Structure DescriptiveComplexity

/-- The ordered expansion of the vocabulary of CNF formulas. -/
abbrev L1 : Language := Language.sat.sum Language.order

/-- The tags of the output elements. -/
inductive OTag : Type
  | inst
  | s0
  | s0p (p : Bool)
  | s0d (p q : Bool)
  | cl
  | cll (p : Bool)
  | clld (p q : Bool)
  | clr (p : Bool)
  | clrd (p q : Bool)
  | z
  | zp (p : Bool)
  | zd (p q : Bool)
  deriving DecidableEq, Fintype

/-! ### Formula builders -/

/-- The clause symbol over the ordered expansion. -/
abbrev oIsClause : L1.Relations 1 := Sum.inl satIsClause

/-- The positive occurrence symbol over the ordered expansion. -/
abbrev oPosIn : L1.Relations 2 := Sum.inl satPosIn

/-- The negative occurrence symbol over the ordered expansion. -/
abbrev oNegIn : L1.Relations 2 := Sum.inl satNegIn

section Builders

variable {α : Type}

/-- Equality of two variables. -/
noncomputable def eqF (x y : α) : L1.Formula α := Term.equal (Term.var x) (Term.var y)

/-- A Lean proposition, as a formula. -/
noncomputable def boolF (b : Prop) [Decidable b] : L1.Formula α := if b then ⊤ else ⊥

/-- `x` is a clause. -/
noncomputable def clauseF (x : α) : L1.Formula α :=
  Relations.formula₁ oIsClause (Term.var x)

/-- `y` occurs positively in `x`. -/
noncomputable def posInF (x y : α) : L1.Formula α :=
  Relations.formula₂ oPosIn (Term.var x) (Term.var y)

/-- `y` occurs negatively in `x`. -/
noncomputable def negInF (x y : α) : L1.Formula α :=
  Relations.formula₂ oNegIn (Term.var x) (Term.var y)

/-- The literal `(a, p)` occurs in the clause `c`. -/
noncomputable def litF (p : Bool) (c a : α) : L1.Formula α := if p then negInF c a else posInF c a

/-- `(a, p) < (a', p')` lexicographically. -/
noncomputable def lexLtF (a a' : α) (p p' : Bool) : L1.Formula α :=
  ltF (L := Language.sat) a a' ⊔ (eqF a a' ⊓ boolF (p < p'))

/-- `(a'', q) ≤ (a, p)` lexicographically. -/
noncomputable def lexLeF (a'' a : α) (q p : Bool) : L1.Formula α :=
  ltF (L := Language.sat) a'' a ⊔ (eqF a'' a ⊓ boolF (q ≤ p))

/-- `x` is the minimum. -/
noncomputable abbrev mnF (x : α) : L1.Formula α := minF (L := Language.sat) x

/-- The input is nice. -/
noncomputable def niceF : L1.Formula α :=
  ((LHom.sumInl : Language.sat →ᴸ L1).onSentence niceSentence).relabel Empty.elim

variable {A : Type} [Language.sat.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_eqF (x y : α) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp] theorem realize_boolF (b : Prop) [Decidable b] : (boolF b : L1.Formula α).Realize v ↔ b := by
  unfold boolF; split_ifs with h <;> simp [h]

@[simp] theorem realize_clauseF (x : α) :
    (clauseF x).Realize v ↔ RelMap satIsClause ![v x] := by
  rw [clauseF, Formula.realize_rel₁]
  exact relMap_sumInl _ _

@[simp] theorem realize_posInF (x y : α) :
    (posInF x y).Realize v ↔ RelMap satPosIn ![v x, v y] := by
  rw [posInF, Formula.realize_rel₂]
  exact relMap_sumInl _ _

@[simp] theorem realize_negInF (x y : α) :
    (negInF x y).Realize v ↔ RelMap satNegIn ![v x, v y] := by
  rw [negInF, Formula.realize_rel₂]
  exact relMap_sumInl _ _

/-- The literal `(a, p)` occurs in `c`, semantically. -/
def LitIn (p : Bool) (c a : A) : Prop :=
  if p then RelMap satNegIn ![c, a] else RelMap satPosIn ![c, a]

@[simp] theorem realize_litF (p : Bool) (c a : α) :
    (litF p c a).Realize v ↔ LitIn p (v c) (v a) := by
  cases p <;> simp [litF, LitIn]

@[simp] theorem realize_lexLtF (a a' : α) (p p' : Bool) :
    (lexLtF a a' p p').Realize v ↔ v a < v a' ∨ (v a = v a' ∧ p < p') := by
  simp [lexLtF]

@[simp] theorem realize_lexLeF (a'' a : α) (q p : Bool) :
    (lexLeF a'' a q p).Realize v ↔ v a'' < v a ∨ (v a'' = v a ∧ q ≤ p) := by
  simp [lexLeF]

theorem realize_mnF (x : α) : (mnF x).Realize v ↔ ∀ a : A, v x ≤ a := realize_minF x

@[simp] theorem realize_niceF : (niceF : L1.Formula α).Realize v ↔ IsNice A := by
  rw [niceF, Formula.realize_relabel, ← realize_niceSentence]
  have h : (v ∘ (Empty.elim : Empty → α)) = default := funext fun e => e.elim
  rw [h]
  exact LHom.realize_onSentence (L' := L1) A LHom.sumInl niceSentence

end Builders

/-! ### The defining formulas -/

/-- The `j`-th coordinate of the first argument. -/
abbrev c0 {n : ℕ} [NeZero n] (j : Fin 4) : Fin n × Fin 4 := (0, j)

/-- The `j`-th coordinate of the second argument. -/
abbrev c1 (j : Fin 4) : Fin 2 × Fin 4 := (1, j)

/-- The domain formulas. -/
noncomputable def domFm : OTag → L1.Formula (Fin 4)
  | .inst => mnF 0 ⊓ mnF 1 ⊓ mnF 2 ⊓ mnF 3 ⊓ niceF
  | .s0 => mnF 0 ⊓ mnF 1 ⊓ mnF 2 ⊓ mnF 3
  | .s0p _ => mnF 1 ⊓ mnF 2 ⊓ mnF 3
  | .s0d p q => lexLeF 1 0 q p ⊓ mnF 2 ⊓ mnF 3
  | .cl => clauseF 0 ⊓ mnF 1 ⊓ mnF 2 ⊓ mnF 3
  | .cll p => clauseF 0 ⊓ litF p 0 1 ⊓ mnF 2 ⊓ mnF 3
  | .clld p q => clauseF 0 ⊓ litF p 0 1 ⊓ lexLeF 2 1 q p ⊓ mnF 3
  | .clr _ => clauseF 0 ⊓ ∼(mnF 1) ⊓ mnF 3
  | .clrd p q => clauseF 0 ⊓ ∼(mnF 1) ⊓ lexLeF 3 2 q p
  | .z => mnF 1 ⊓ mnF 2 ⊓ mnF 3
  | .zp _ => ∼(eqF 1 0) ⊓ mnF 2 ⊓ mnF 3
  | .zd p q => ∼(eqF 1 0) ⊓ lexLeF 2 1 q p ⊓ mnF 3

/-- `sStr`: the strings of `S`. -/
noncomputable def sStrFm : OTag → L1.Formula (Fin 1 × Fin 4)
  | .s0 => ⊤
  | .cl => ⊤
  | _ => ⊥

/-- `zStr`: the strings of `Z`. -/
noncomputable def zStrFm : OTag → L1.Formula (Fin 1 × Fin 4)
  | .z => ⊤
  | _ => ⊥

/-- `pos`: the positions of each string. -/
noncomputable def posFm : OTag → OTag → L1.Formula (Fin 2 × Fin 4)
  | .s0, .s0p _ => ⊤
  | .cl, .cll _ => eqF (c0 0) (c1 0)
  | .cl, .clr _ => eqF (c0 0) (c1 0)
  | .z, .zp _ => eqF (c0 0) (c1 0)
  | _, _ => ⊥

/-- `posLt`: the order of the positions of each string. -/
noncomputable def posLtFm : OTag → OTag → L1.Formula (Fin 2 × Fin 4)
  | .s0p p, .s0p p' => lexLtF (c0 0) (c1 0) p p'
  | .zp p, .zp p' => eqF (c0 0) (c1 0) ⊓ lexLtF (c0 1) (c1 1) p p'
  | .cll _, .cll _ => eqF (c0 0) (c1 0) ⊓ ltF (L := Language.sat) (c0 1) (c1 1)
  | .cll _, .clr _ => eqF (c0 0) (c1 0) ⊓ ltF (L := Language.sat) (c0 1) (c1 1)
  | .clr _, .cll _ => eqF (c0 0) (c1 0) ⊓ leF (L := Language.sat) (c0 1) (c1 1)
  | .clr p, .clr p' => eqF (c0 0) (c1 0) ⊓ (ltF (L := Language.sat) (c0 1) (c1 1) ⊔
      (eqF (c0 1) (c1 1) ⊓ (ltF (L := Language.sat) (c1 2) (c0 2) ⊔
        (eqF (c0 2) (c1 2) ⊓ boolF (p < p')))))
  | _, _ => ⊥

/-- `digit`: the digits of each position. -/
noncomputable def digitFm : OTag → OTag → L1.Formula (Fin 2 × Fin 4)
  | .s0p p, .s0d p' _ => eqF (c0 0) (c1 0) ⊓ boolF (p = p')
  | .cll p, .clld p' _ => eqF (c0 0) (c1 0) ⊓ eqF (c0 1) (c1 1) ⊓ boolF (p = p')
  | .clr p, .clrd p' _ => eqF (c0 0) (c1 0) ⊓ eqF (c0 1) (c1 1) ⊓
      eqF (c0 2) (c1 2) ⊓ boolF (p = p')
  | .zp p, .zd p' _ => eqF (c0 0) (c1 0) ⊓ eqF (c0 1) (c1 1) ⊓ boolF (p = p')
  | _, _ => ⊥

/-- `digitLt`: the order of the digits of each position. -/
noncomputable def digitLtFm : OTag → OTag → L1.Formula (Fin 2 × Fin 4)
  | .s0d p q, .s0d p' q' => eqF (c0 0) (c1 0) ⊓ boolF (p = p') ⊓ lexLtF (c0 1) (c1 1) q q'
  | .clld p q, .clld p' q' => eqF (c0 0) (c1 0) ⊓ eqF (c0 1) (c1 1) ⊓ boolF (p = p') ⊓
      lexLtF (c0 2) (c1 2) q q'
  | .clrd p q, .clrd p' q' => eqF (c0 0) (c1 0) ⊓ eqF (c0 1) (c1 1) ⊓
      eqF (c0 2) (c1 2) ⊓ boolF (p = p') ⊓ lexLtF (c0 3) (c1 3) q q'
  | .zd p q, .zd p' q' => eqF (c0 0) (c1 0) ⊓ eqF (c0 1) (c1 1) ⊓ boolF (p = p') ⊓
      lexLtF (c0 2) (c1 2) q q'
  | _, _ => ⊥

/-- `one`: every digit is `1`. -/
noncomputable def oneFm : OTag → L1.Formula (Fin 1 × Fin 4)
  | .s0d _ _ => ⊤
  | .clld _ _ => ⊤
  | .clrd _ _ => ⊤
  | .zd _ _ => ⊤
  | _ => ⊥

/-- The interpretation. -/
noncomputable def outInterp : RelFOInterpretation L1 Spec.L OTag 4 where
  relFormula {n} R :=
    match n, R with
    | _, .sStr => fun t => sStrFm (t 0)
    | _, .zStr => fun t => zStrFm (t 0)
    | _, .pos => fun t => posFm (t 0) (t 1)
    | _, .posLt => fun t => posLtFm (t 0) (t 1)
    | _, .digit => fun t => digitFm (t 0) (t 1)
    | _, .digitLt => fun t => digitLtFm (t 0) (t 1)
    | _, .one => fun t => oneFm (t 0)
  domFormula := domFm

/-! ### Semantics on raw tagged tuples -/

/-- Raw tagged tuples. -/
abbrev XT (A : Type) : Type := OTag × (Fin 4 → A)

/-- String identities. -/
inductive SId (A : Type) : Type
  | s0
  | cl (c : A)
  | z (i : A)
  deriving DecidableEq

/-- Position identities. -/
inductive PId (A : Type) : Type
  | s0 (a : A) (p : Bool)
  | cl (c a : A) (p : Bool)
  | r (c b a : A) (p : Bool)
  | z (i a : A) (p : Bool)
  deriving DecidableEq

section Sem

variable {A : Type}

/-- The string a string element is. -/
def strOf : XT A → Option (SId A)
  | (.s0, _) => some .s0
  | (.cl, w) => some (.cl (w 0))
  | (.z, w) => some (.z (w 0))
  | _ => none

/-- The string a position element belongs to. -/
def posStr : XT A → Option (SId A)
  | (.s0p _, _) => some .s0
  | (.cll _, w) => some (.cl (w 0))
  | (.clr _, w) => some (.cl (w 0))
  | (.zp _, w) => some (.z (w 0))
  | _ => none

/-- The position a position element is. -/
def pidPos : XT A → Option (PId A)
  | (.s0p p, w) => some (.s0 (w 0) p)
  | (.cll p, w) => some (.cl (w 0) (w 1) p)
  | (.clr p, w) => some (.r (w 0) (w 1) (w 2) p)
  | (.zp p, w) => some (.z (w 0) (w 1) p)
  | _ => none

/-- The position a digit element belongs to. -/
def pidDig : XT A → Option (PId A)
  | (.s0d p _, w) => some (.s0 (w 0) p)
  | (.clld p _, w) => some (.cl (w 0) (w 1) p)
  | (.clrd p _, w) => some (.r (w 0) (w 1) (w 2) p)
  | (.zd p _, w) => some (.z (w 0) (w 1) p)
  | _ => none

/-- The key of a position in the order of its string. -/
abbrev PKey (A : Type) : Type := A ×ₗ Bool ×ₗ WithBot Aᵒᵈ ×ₗ Bool

/-- The key of a position. -/
def pkey : XT A → PKey A
  | (.s0p p, w) => toLex (w 0, toLex (false, toLex (⊥, p)))
  | (.zp p, w) => toLex (w 1, toLex (false, toLex (⊥, p)))
  | (.cll _, w) => toLex (w 1, toLex (true, toLex (⊥, false)))
  | (.clr p, w) => toLex (w 1, toLex (false, toLex (((OrderDual.toDual (w 2) : Aᵒᵈ) : WithBot Aᵒᵈ), p)))
  | (_, w) => toLex (w 0, toLex (false, toLex (⊥, false)))

/-- The key of a digit in the order of the digits of its position. -/
def dkey : XT A → A ×ₗ Bool
  | (.s0d _ q, w) => toLex (w 1, q)
  | (.clld _ q, w) => toLex (w 2, q)
  | (.clrd _ q, w) => toLex (w 3, q)
  | (.zd _ q, w) => toLex (w 2, q)
  | (_, w) => toLex (w 0, false)

/-- `sStr`, semantically. -/
def SemS (x : XT A) : Prop := x.1 = .s0 ∨ x.1 = .cl

/-- `zStr`, semantically. -/
def SemZ (x : XT A) : Prop := x.1 = .z

/-- `pos`, semantically. -/
def SemPos (s p : XT A) : Prop := (strOf s).isSome ∧ strOf s = posStr p

/-- `digit`, semantically. -/
def SemDigit (p d : XT A) : Prop := (pidPos p).isSome ∧ pidPos p = pidDig d

/-- `one`, semantically. -/
def SemOne (d : XT A) : Prop := (pidDig d).isSome

variable [LinearOrder A]

/-- `posLt`, semantically. -/
def SemPosLt (p q : XT A) : Prop := (posStr p).isSome ∧ posStr p = posStr q ∧ pkey p < pkey q

/-- `digitLt`, semantically. -/
def SemDigitLt (d d' : XT A) : Prop := (pidDig d).isSome ∧ pidDig d = pidDig d' ∧ dkey d < dkey d'

/-- `a` is the minimum. -/
def IsMin (a : A) : Prop := ∀ b : A, a ≤ b

variable [Language.sat.Structure A]

/-- The domain, semantically. -/
def DomSem : OTag → (Fin 4 → A) → Prop
  | .inst, w => IsMin (w 0) ∧ IsMin (w 1) ∧ IsMin (w 2) ∧ IsMin (w 3) ∧ IsNice A
  | .s0, w => IsMin (w 0) ∧ IsMin (w 1) ∧ IsMin (w 2) ∧ IsMin (w 3)
  | .s0p _, w => IsMin (w 1) ∧ IsMin (w 2) ∧ IsMin (w 3)
  | .s0d p q, w => (w 1 < w 0 ∨ (w 1 = w 0 ∧ q ≤ p)) ∧ IsMin (w 2) ∧ IsMin (w 3)
  | .cl, w => RelMap satIsClause ![w 0] ∧ IsMin (w 1) ∧ IsMin (w 2) ∧ IsMin (w 3)
  | .cll p, w => RelMap satIsClause ![w 0] ∧ LitIn p (w 0) (w 1) ∧ IsMin (w 2) ∧ IsMin (w 3)
  | .clld p q, w => RelMap satIsClause ![w 0] ∧ LitIn p (w 0) (w 1) ∧
      (w 2 < w 1 ∨ (w 2 = w 1 ∧ q ≤ p)) ∧ IsMin (w 3)
  | .clr _, w => RelMap satIsClause ![w 0] ∧ ¬ IsMin (w 1) ∧ IsMin (w 3)
  | .clrd p q, w => RelMap satIsClause ![w 0] ∧ ¬ IsMin (w 1) ∧ (w 3 < w 2 ∨ (w 3 = w 2 ∧ q ≤ p))
  | .z, w => IsMin (w 1) ∧ IsMin (w 2) ∧ IsMin (w 3)
  | .zp _, w => w 1 ≠ w 0 ∧ IsMin (w 2) ∧ IsMin (w 3)
  | .zd p q, w => w 1 ≠ w 0 ∧ (w 2 < w 1 ∨ (w 2 = w 1 ∧ q ≤ p)) ∧ IsMin (w 3)

end Sem

/-! ### The defining formulas compute the semantics -/

section Realize

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

@[simp] theorem bool_true_lt_false : (true < false) ↔ False := by decide

theorem realize_domFm (t : OTag) (w : Fin 4 → A) : (domFm t).Realize w ↔ DomSem t w := by
  cases t <;> simp [domFm, DomSem, IsMin, and_assoc]

theorem realize_sStrFm (t : OTag) (w : Fin 1 × Fin 4 → A) :
    (sStrFm t).Realize w ↔ SemS (t, fun j => w (0, j)) := by
  cases t <;> simp [sStrFm, SemS]

theorem realize_zStrFm (t : OTag) (w : Fin 1 × Fin 4 → A) :
    (zStrFm t).Realize w ↔ SemZ (t, fun j => w (0, j)) := by
  cases t <;> simp [zStrFm, SemZ]

theorem realize_oneFm (t : OTag) (w : Fin 1 × Fin 4 → A) :
    (oneFm t).Realize w ↔ SemOne (t, fun j => w (0, j)) := by
  cases t <;> simp [oneFm, SemOne, pidDig]

theorem realize_posFm (t t' : OTag) (w : Fin 2 × Fin 4 → A) :
    (posFm t t').Realize w ↔ SemPos (t, fun j => w (0, j)) (t', fun j => w (1, j)) := by
  cases t <;> cases t' <;> simp [posFm, SemPos, strOf, posStr, c0, c1]

theorem realize_posLtFm (t t' : OTag) (w : Fin 2 × Fin 4 → A) :
    (posLtFm t t').Realize w ↔ SemPosLt (t, fun j => w (0, j)) (t', fun j => w (1, j)) := by
  cases t <;> cases t' <;>
    simp [posLtFm, SemPosLt, posStr, pkey, Prod.Lex.toLex_lt_toLex, c0, c1, le_iff_lt_or_eq]

theorem realize_digitFm (t t' : OTag) (w : Fin 2 × Fin 4 → A) :
    (digitFm t t').Realize w ↔ SemDigit (t, fun j => w (0, j)) (t', fun j => w (1, j)) := by
  cases t <;> cases t' <;> simp [digitFm, SemDigit, pidPos, pidDig, c0, c1, and_assoc]

theorem realize_digitLtFm (t t' : OTag) (w : Fin 2 × Fin 4 → A) :
    (digitLtFm t t').Realize w ↔ SemDigitLt (t, fun j => w (0, j)) (t', fun j => w (1, j)) := by
  cases t <;> cases t' <;>
    simp [digitLtFm, SemDigitLt, pidDig, dkey, Prod.Lex.toLex_lt_toLex, c0, c1, and_assoc]

end Realize

/-! ### The relations of the output structure -/

section Out

variable {A : Type} [Language.sat.Structure A] [LinearOrder A]

/-- The output structure. -/
abbrev Out (A : Type) [Language.sat.Structure A] [LinearOrder A] : Type := outInterp.MapRel A

theorem out_dom (x : Out A) : DomSem x.1.1 x.1.2 := (realize_domFm _ _).mp x.2

theorem out_sStr (x : Out A) : RelMap amSStr ![x] ↔ SemS x.1 := by
  rw [RelFOInterpretation.relMap_mapRel]
  change (sStrFm (![x] 0).1.1).Realize _ ↔ _
  rw [realize_sStrFm]
  rfl

theorem out_zStr (x : Out A) : RelMap amZStr ![x] ↔ SemZ x.1 := by
  rw [RelFOInterpretation.relMap_mapRel]
  change (zStrFm (![x] 0).1.1).Realize _ ↔ _
  rw [realize_zStrFm]
  rfl

theorem out_one (x : Out A) : RelMap amOne ![x] ↔ SemOne x.1 := by
  rw [RelFOInterpretation.relMap_mapRel]
  change (oneFm (![x] 0).1.1).Realize _ ↔ _
  rw [realize_oneFm]
  rfl

theorem out_pos (x y : Out A) : RelMap amPos ![x, y] ↔ SemPos x.1 y.1 := by
  rw [RelFOInterpretation.relMap_mapRel]
  change (posFm (![x, y] 0).1.1 (![x, y] 1).1.1).Realize _ ↔ _
  rw [realize_posFm]
  rfl

theorem out_posLt (x y : Out A) : RelMap amPosLt ![x, y] ↔ SemPosLt x.1 y.1 := by
  rw [RelFOInterpretation.relMap_mapRel]
  change (posLtFm (![x, y] 0).1.1 (![x, y] 1).1.1).Realize _ ↔ _
  rw [realize_posLtFm]
  rfl

theorem out_digit (x y : Out A) : RelMap amDigit ![x, y] ↔ SemDigit x.1 y.1 := by
  rw [RelFOInterpretation.relMap_mapRel]
  change (digitFm (![x, y] 0).1.1 (![x, y] 1).1.1).Realize _ ↔ _
  rw [realize_digitFm]
  rfl

theorem out_digitLt (x y : Out A) : RelMap amDigitLt ![x, y] ↔ SemDigitLt x.1 y.1 := by
  rw [RelFOInterpretation.relMap_mapRel]
  change (digitLtFm (![x, y] 0).1.1 (![x, y] 1).1.1).Realize _ ↔ _
  rw [realize_digitLtFm]
  rfl

end Out

end AMProof
