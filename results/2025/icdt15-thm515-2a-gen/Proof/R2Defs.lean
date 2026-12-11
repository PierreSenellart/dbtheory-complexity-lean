import Proof.PHP
import Proof.Bridge
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Ordered

/-!
# Reduction 2: from PHP to the complement of the problem – definitions

A PHP instance `A` is encoded as an annotated Boolean CQ: the query has one atom
`r(z)` or `r(z, z)` per symbol `r`, each coordinate `c` is a positive example
(the factor), and the target is the negative example. Relation symbols and values
of the target are named by one-hot bit sets on positions indexed by the
elements of `A`.

Output elements are tagged triples; a tag fixes how many coordinates are
significant, the others being the least element.
-/

set_option linter.unusedSectionVars false

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity

/-- The tags of Reduction 2. -/
inductive T2
  | p0 | p1 | pe | v0 | v1 | ne | q | x | b | qf1 | qf2
  | xu0 | xu1 | xb00 | xb01 | xb10 | xb11 | bf1 | bf2
  deriving DecidableEq

instance : Fintype T2 := ⟨{.p0, .p1, .pe, .v0, .v1, .ne, .q, .x, .b, .qf1, .qf2, .xu0, .xu1,
  .xb00, .xb01, .xb10, .xb11, .bf1, .bf2}, by intro x; cases x <;> simp⟩

instance : Nonempty T2 := ⟨.p0⟩

namespace T2

/-- The number of significant coordinates. -/
def sig : T2 → ℕ
  | p0 | p1 | v0 | v1 | q | b => 0
  | pe | ne | x | qf1 | qf2 => 1
  | xu0 | xu1 | xb00 | xb01 | xb10 | xb11 | bf1 => 2
  | bf2 => 3

def isPos : T2 → Bool
  | p0 | p1 | pe => true
  | _ => false

/-- The strict order between constant position tags (and constants below `pe`). -/
def ltTag : T2 → T2 → Bool
  | p0, p1 => true
  | p0, pe => true
  | p1, pe => true
  | _, _ => false

def isFact : T2 → Bool
  | qf1 | qf2 | xu0 | xu1 | xb00 | xb01 | xb10 | xb11 | bf1 | bf2 => true
  | _ => false

/-- The coordinate holding the relation symbol of a fact. -/
def symCoord : T2 → Fin 3
  | xu0 | xu1 | xb00 | xb01 | xb10 | xb11 => 1
  | _ => 0

/-- The example a fact belongs to. -/
def exOf : T2 → Option T2
  | qf1 | qf2 => some q
  | xu0 | xu1 | xb00 | xb01 | xb10 | xb11 => some x
  | bf1 | bf2 => some b
  | _ => none

/-- The argument of a fact at a position: the tag of the value and, for a
name element, the coordinate of the fact holding its index. -/
def argSpec : T2 → T2 → Option (T2 × Option (Fin 3))
  | qf1, p0 => some (v0, none)
  | qf2, p0 => some (v0, none)
  | qf2, p1 => some (v0, none)
  | xu0, p0 => some (v0, none)
  | xu1, p0 => some (v1, none)
  | xb00, p0 => some (v0, none)
  | xb00, p1 => some (v0, none)
  | xb01, p0 => some (v0, none)
  | xb01, p1 => some (v1, none)
  | xb10, p0 => some (v1, none)
  | xb10, p1 => some (v0, none)
  | xb11, p0 => some (v1, none)
  | xb11, p1 => some (v1, none)
  | bf1, p0 => some (ne, some 1)
  | bf2, p0 => some (ne, some 1)
  | bf2, p1 => some (ne, some 2)
  | _, _ => none

end T2

section Sem

variable {A : Type} [Language.php.Structure A] [LinearOrder A]

/-- The extra validity condition of a tag. -/
def ExtraV (t : T2) (w : Fin 3 → A) : Prop :=
  match t with
  | .x => PCrd (w 0)
  | .qf1 => PSym1 (w 0)
  | .qf2 => PSym2 (w 0)
  | .xu0 => PCrd (w 0) ∧ PSym1 (w 1) ∧ PU (w 1) (w 0) false
  | .xu1 => PCrd (w 0) ∧ PSym1 (w 1) ∧ PU (w 1) (w 0) true
  | .xb00 => PCrd (w 0) ∧ PSym2 (w 1) ∧ PB2 (w 1) (w 0) false false
  | .xb01 => PCrd (w 0) ∧ PSym2 (w 1) ∧ PB2 (w 1) (w 0) false true
  | .xb10 => PCrd (w 0) ∧ PSym2 (w 1) ∧ PB2 (w 1) (w 0) true false
  | .xb11 => PCrd (w 0) ∧ PSym2 (w 1) ∧ PB2 (w 1) (w 0) true true
  | .bf1 => PF1 (w 0) (w 1)
  | .bf2 => PF2 (w 0) (w 1) (w 2)
  | _ => True

/-- A valid output element: the insignificant coordinates are least, and the
extra condition holds. -/
def Valid2 (e : T2 × (Fin 3 → A)) : Prop :=
  (∀ j : Fin 3, e.1.sig ≤ j → IsBot (e.2 j)) ∧ ExtraV e.1 e.2

abbrev O2 (A : Type) := T2 × (Fin 3 → A)

def OPos (x : O2 A) : Prop := Valid2 x ∧ x.1.isPos = true
def OLt (x y : O2 A) : Prop := Valid2 x ∧ Valid2 y ∧
  (x.1.ltTag y.1 = true ∨ (x.1 = .pe ∧ y.1 = .pe ∧ x.2 0 < y.2 0))
def OBit (x p : O2 A) : Prop := Valid2 x ∧ Valid2 p ∧
  ((x.1 = .v1 ∧ p.1 = .p0) ∨ (x.1 = .ne ∧ p.1 = .pe ∧ x.2 0 = p.2 0))
def OQry (x : O2 A) : Prop := Valid2 x ∧ x.1 = .q
def OPosEx (x : O2 A) : Prop := Valid2 x ∧ x.1 = .x
def ONegEx (x : O2 A) : Prop := Valid2 x ∧ x.1 = .b
def OSym (f s : O2 A) : Prop := Valid2 f ∧ Valid2 s ∧
  f.1.isFact = true ∧ s.1 = .ne ∧ s.2 0 = f.2 f.1.symCoord
def OFactOf (f e : O2 A) : Prop := Valid2 f ∧ Valid2 e ∧
  f.1.exOf = some e.1 ∧ (e.1 = .x → e.2 0 = f.2 0)
def OArg (f p y : O2 A) : Prop := Valid2 f ∧ Valid2 p ∧ Valid2 y ∧
  ∃ t oj, T2.argSpec f.1 p.1 = some (t, oj) ∧ y.1 = t ∧ ∀ j, oj = some j → y.2 0 = f.2 j

end Sem

/-! ### Formulas -/

section Formulas

variable {n : ℕ}

abbrev LO : Language := Language.php.sum Language.order

abbrev pS {k : ℕ} (R : Language.php.Relations k) : LO.Relations k := Sum.inl R

def pAtom1 (R : Language.php.Relations 1) (x : Fin n × Fin 3) : LO.Formula (Fin n × Fin 3) :=
  Relations.formula₁ (pS R) (Term.var x)
def pAtom2 (R : Language.php.Relations 2) (x y : Fin n × Fin 3) : LO.Formula (Fin n × Fin 3) :=
  Relations.formula₂ (pS R) (Term.var x) (Term.var y)
def pAtom3 (R : Language.php.Relations 3) (x y z : Fin n × Fin 3) :
    LO.Formula (Fin n × Fin 3) :=
  Relations.formula (pS R) ![Term.var x, Term.var y, Term.var z]

def sym1F (x : Fin n × Fin 3) : LO.Formula (Fin n × Fin 3) :=
  pAtom1 pbS1 x ⊓ ∼(pAtom1 pbS2 x)

def puF (b : Bool) (r c : Fin n × Fin 3) : LO.Formula (Fin n × Fin 3) :=
  match b with
  | false => pAtom2 pbU0 r c
  | true => pAtom2 pbU1 r c

def pb2F (b b' : Bool) (r c : Fin n × Fin 3) : LO.Formula (Fin n × Fin 3) :=
  match b, b' with
  | false, false => pAtom2 pbB00 r c
  | false, true => pAtom2 pbB01 r c
  | true, false => pAtom2 pbB10 r c
  | true, true => pAtom2 pbB11 r c

/-- The extra validity condition, as a formula on argument `i`. -/
noncomputable def extraF (t : T2) (i : Fin n) : LO.Formula (Fin n × Fin 3) :=
  match t with
  | .x => pAtom1 pbCrd (i, 0)
  | .qf1 => sym1F (i, 0)
  | .qf2 => pAtom1 pbS2 (i, 0)
  | .xu0 => pAtom1 pbCrd (i, 0) ⊓ sym1F (i, 1) ⊓ puF false (i, 1) (i, 0)
  | .xu1 => pAtom1 pbCrd (i, 0) ⊓ sym1F (i, 1) ⊓ puF true (i, 1) (i, 0)
  | .xb00 => pAtom1 pbCrd (i, 0) ⊓ pAtom1 pbS2 (i, 1) ⊓ pb2F false false (i, 1) (i, 0)
  | .xb01 => pAtom1 pbCrd (i, 0) ⊓ pAtom1 pbS2 (i, 1) ⊓ pb2F false true (i, 1) (i, 0)
  | .xb10 => pAtom1 pbCrd (i, 0) ⊓ pAtom1 pbS2 (i, 1) ⊓ pb2F true false (i, 1) (i, 0)
  | .xb11 => pAtom1 pbCrd (i, 0) ⊓ pAtom1 pbS2 (i, 1) ⊓ pb2F true true (i, 1) (i, 0)
  | .bf1 => sym1F (i, 0) ⊓ pAtom1 pbBv (i, 1) ⊓ pAtom2 pbF1 (i, 0) (i, 1)
  | .bf2 => pAtom1 pbS2 (i, 0) ⊓ pAtom1 pbBv (i, 1) ⊓ pAtom1 pbBv (i, 2) ⊓
      pAtom3 pbF2 (i, 0) (i, 1) (i, 2)
  | _ => ⊤

/-- Validity of argument `i` with tag `t`. -/
noncomputable def validF (t : T2) (i : Fin n) : LO.Formula (Fin n × Fin 3) :=
  (Formula.iInf fun j : Fin 3 => if t.sig ≤ j then botF (L := Language.php) (i, j) else ⊤) ⊓
    extraF t i

noncomputable def eqF (x y : Fin n × Fin 3) : LO.Formula (Fin n × Fin 3) :=
  Term.equal (Term.var x) (Term.var y)

noncomputable def condF (c : Prop) [Decidable c] (φ : LO.Formula (Fin n × Fin 3)) :
    LO.Formula (Fin n × Fin 3) := if c then φ else ⊥

end Formulas

/-- The interpretation of Reduction 2. -/
noncomputable def interp2 : FOInterpretation LO Language.cqGen T2 3 where
  relFormula {n} R ts :=
    match n, R with
    | _, .isPos => validF (ts 0) 0 ⊓ condF (ts 0).isPos ⊤
    | _, .lt => validF (ts 0) 0 ⊓ validF (ts 1) 1 ⊓
        (condF ((ts 0).ltTag (ts 1)) ⊤ ⊔
          condF (ts 0 = .pe ∧ ts 1 = .pe) (ltF (L := Language.php) (0, 0) (1, 0)))
    | _, .bit => validF (ts 0) 0 ⊓ validF (ts 1) 1 ⊓
        (condF (ts 0 = .v1 ∧ ts 1 = .p0) ⊤ ⊔ condF (ts 0 = .ne ∧ ts 1 = .pe) (eqF (0, 0) (1, 0)))
    | _, .query => validF (ts 0) 0 ⊓ condF (ts 0 = .q) ⊤
    | _, .posEx => validF (ts 0) 0 ⊓ condF (ts 0 = .x) ⊤
    | _, .negEx => validF (ts 0) 0 ⊓ condF (ts 0 = .b) ⊤
    | _, .sym => validF (ts 0) 0 ⊓ validF (ts 1) 1 ⊓
        condF ((ts 0).isFact = true ∧ ts 1 = .ne) (eqF (1, 0) (0, (ts 0).symCoord))
    | _, .factOf => validF (ts 0) 0 ⊓ validF (ts 1) 1 ⊓
        condF ((ts 0).exOf = some (ts 1)) (condF (ts 1 = .x) (eqF (1, 0) (0, 0)) ⊔ condF (ts 1 ≠ .x) ⊤)
    | _, .arg => validF (ts 0) 0 ⊓ validF (ts 1) 1 ⊓ validF (ts 2) 2 ⊓
        match T2.argSpec (ts 0) (ts 1) with
        | some (t, none) => condF (ts 2 = t) ⊤
        | some (t, some j) => condF (ts 2 = t) (eqF (2, 0) (0, j))
        | none => ⊥
    | _, .tup => ⊥

section Realize

variable {A : Type} [Language.php.Structure A] [LinearOrder A] {n : ℕ}
  (v : Fin n × Fin 3 → A)

theorem realize_condF (c : Prop) [Decidable c] (φ : LO.Formula (Fin n × Fin 3)) :
    (condF c φ).Realize v ↔ c ∧ φ.Realize v := by
  unfold condF; split_ifs with h <;> simp [h]

theorem realize_eqF (x y : Fin n × Fin 3) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

theorem realize_pAtom1 (R : Language.php.Relations 1) (x : Fin n × Fin 3) :
    (pAtom1 R x).Realize v ↔ RelMap R ![v x] := by
  simp only [pAtom1, Formula.realize_rel₁, Term.realize_var]
  rfl

theorem realize_pAtom2 (R : Language.php.Relations 2) (x y : Fin n × Fin 3) :
    (pAtom2 R x y).Realize v ↔ RelMap R ![v x, v y] := by
  simp only [pAtom2, Formula.realize_rel₂, Term.realize_var]
  rfl

theorem realize_pAtom3 (R : Language.php.Relations 3) (x y z : Fin n × Fin 3) :
    (pAtom3 R x y z).Realize v ↔ RelMap R ![v x, v y, v z] := by
  simp only [pAtom3, realize_rel₃, Term.realize_var]
  rfl

theorem realize_sym1F (x : Fin n × Fin 3) : (sym1F x).Realize v ↔ PSym1 (v x) := by
  simp only [sym1F, Formula.realize_inf, Formula.realize_not, realize_pAtom1]; rfl

theorem realize_puF (b : Bool) (r c : Fin n × Fin 3) :
    (puF b r c).Realize v ↔ PU (v r) (v c) b := by
  cases b <;> simp only [puF, PU, realize_pAtom2]

theorem realize_pb2F (b b' : Bool) (r c : Fin n × Fin 3) :
    (pb2F b b' r c).Realize v ↔ PB2 (v r) (v c) b b' := by
  cases b <;> cases b' <;> simp only [pb2F, PB2, realize_pAtom2]

theorem realize_extraF (t : T2) (i : Fin n) :
    (extraF t i).Realize v ↔ ExtraV t (fun j => v (i, j)) := by
  cases t <;> simp only [extraF, ExtraV, Formula.realize_inf, Formula.realize_top,
    realize_pAtom1, realize_pAtom2, realize_pAtom3, realize_sym1F, realize_puF, realize_pb2F,
    PCrd, PSym2, PF1, PF2, PBV, and_assoc]

theorem realize_validF (t : T2) (i : Fin n) :
    (validF t i).Realize v ↔ Valid2 (t, fun j => v (i, j)) := by
  unfold validF Valid2
  rw [Formula.realize_inf, Formula.realize_iInf, realize_extraF]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro j
  split_ifs with h
  · simp [realize_botF, h]
  · simp [h]

end Realize

section MapSem

variable {A : Type} [Language.php.Structure A] [LinearOrder A]

local notation "M2" => interp2.Map A

theorem valid2_eta (x : O2 A) : Valid2 (x.1, fun j => x.2 j) ↔ Valid2 x := Iff.rfl

macro "r2simp" : tactic => `(tactic| simp only [Formula.realize_inf, Formula.realize_sup,
  Formula.realize_bot, Formula.realize_top, realize_validF, realize_condF, realize_eqF,
  realize_ltF] <;> try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
  Matrix.tail_cons, Matrix.head_cons, valid2_eta, and_true, true_and, and_false, false_and,
  or_false, false_or])

theorem rm2_isPos (x : O2 A) : RelMap (M := M2) cgIsPos ![x] ↔ OPos x := by
  rw [FOInterpretation.relMap_map]
  change (validF _ 0 ⊓ condF _ ⊤).Realize _ ↔ _
  r2simp; rfl

theorem rm2_lt (x y : O2 A) : RelMap (M := M2) cgLt ![x, y] ↔ OLt x y := by
  rw [FOInterpretation.relMap_map]
  change (validF _ 0 ⊓ validF _ 1 ⊓ (condF _ ⊤ ⊔ condF _ (ltF (L := Language.php) (0, 0) (1, 0)))).Realize _ ↔ _
  r2simp; unfold OLt; tauto

theorem rm2_bit (x y : O2 A) : RelMap (M := M2) cgBit ![x, y] ↔ OBit x y := by
  rw [FOInterpretation.relMap_map]
  change (validF _ 0 ⊓ validF _ 1 ⊓ (condF _ ⊤ ⊔ condF _ (eqF (0, 0) (1, 0)))).Realize _ ↔ _
  r2simp; unfold OBit; tauto

theorem rm2_query (x : O2 A) : RelMap (M := M2) cgQuery ![x] ↔ OQry x := by
  rw [FOInterpretation.relMap_map]
  change (validF _ 0 ⊓ condF _ ⊤).Realize _ ↔ _
  r2simp; rfl

theorem rm2_posEx (x : O2 A) : RelMap (M := M2) cgPosEx ![x] ↔ OPosEx x := by
  rw [FOInterpretation.relMap_map]
  change (validF _ 0 ⊓ condF _ ⊤).Realize _ ↔ _
  r2simp; rfl

theorem rm2_negEx (x : O2 A) : RelMap (M := M2) cgNegEx ![x] ↔ ONegEx x := by
  rw [FOInterpretation.relMap_map]
  change (validF _ 0 ⊓ condF _ ⊤).Realize _ ↔ _
  r2simp; rfl

theorem rm2_sym (x y : O2 A) : RelMap (M := M2) cgSym ![x, y] ↔ OSym x y := by
  rw [FOInterpretation.relMap_map]
  change (validF _ 0 ⊓ validF _ 1 ⊓ condF _ (eqF (1, 0) (0, _))).Realize _ ↔ _
  r2simp; unfold OSym; tauto

theorem rm2_factOf (x y : O2 A) : RelMap (M := M2) cgFactOf ![x, y] ↔ OFactOf x y := by
  rw [FOInterpretation.relMap_map]
  change (validF _ 0 ⊓ validF _ 1 ⊓ condF _ (condF _ (eqF (1, 0) (0, 0)) ⊔ condF _ ⊤)).Realize _ ↔ _
  r2simp; unfold OFactOf
  obtain ⟨y1, y2⟩ := y
  by_cases h : y1 = .x
  · subst h; simp; tauto
  · simp [h]; tauto

theorem rm2_tup (x y z : O2 A) : ¬ RelMap (M := M2) cgTup ![x, y, z] := by
  rw [FOInterpretation.relMap_map]
  change ¬ (⊥ : LO.Formula _).Realize _
  simp

theorem rm2_arg (f p y : O2 A) : RelMap (M := M2) cgArg ![f, p, y] ↔ OArg f p y := by
  rw [FOInterpretation.relMap_map]
  change (validF f.1 0 ⊓ validF p.1 1 ⊓ validF y.1 2 ⊓ (match T2.argSpec f.1 p.1 with
        | some (t, none) => condF (y.1 = t) ⊤
        | some (t, some j) => condF (y.1 = t) (eqF (2, 0) (0, j))
        | none => ⊥)).Realize (fun q => ((![f, p, y] : Fin 3 → O2 A) q.1).2 q.2) ↔ _
  unfold OArg
  rcases h : T2.argSpec f.1 p.1 with _ | ⟨t, _ | j⟩ <;> simp only [h] <;> r2simp <;>
    simp <;> tauto

end MapSem

end Gen
