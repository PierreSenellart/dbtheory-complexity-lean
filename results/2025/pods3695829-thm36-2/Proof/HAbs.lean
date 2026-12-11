import Spec
import Proof.HProgram
import DescriptiveComplexity.Problems.Qsat

/-!
# The abstract instance of the hardness reduction

For a QSAT instance `A`, the database `D_φ`, the tuple and the bag, over an abstract type of
constants `Cst A`.
-/

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

namespace Hard

inductive Cst (A : Type) where
  | s | z | o | e
  | var (x : A)
  | cl (c : A)
  | oc (c x : A) (n : Bool)
  deriving DecidableEq

section Defs

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

def IsCl (c : A) : Prop := RelMap qsIsClause ![c]
def Lit (c x : A) (n : Bool) : Prop :=
  if n then RelMap qsNegIn ![c, x] else RelMap qsPosIn ![c, x]
def IsOcc (c x : A) (n : Bool) : Prop := IsCl c ∧ IsQVar x ∧ Lit c x n
def Univ (x : A) : Prop := IsQVar x ∧ IsQAll x
def QFirst (x : A) : Prop := IsQVar x ∧ ∀ y, IsQVar y → ¬ QPrec y x
def QLast (x : A) : Prop := IsQVar x ∧ ∀ y, IsQVar y → ¬ QPrec x y
def QSucc (x y : A) : Prop :=
  IsQVar x ∧ IsQVar y ∧ QPrec x y ∧ ∀ w, IsQVar w → QPrec x w → QPrec w y → False
variable (A) in
def NoVar : Prop := ∀ x : A, ¬ IsQVar x
def ClMin (c : A) : Prop := IsCl c ∧ ∀ d, IsCl d → c ≤ d
def ClMax (c : A) : Prop := IsCl c ∧ ∀ d, IsCl d → d ≤ c
def ClSucc (c d : A) : Prop := IsCl c ∧ IsCl d ∧ c < d ∧ ∀ w, IsCl w → c < w → d ≤ w
def ClStart (u : Cst A) : Prop := (∃ c, u = .cl c ∧ ClMin c) ∨ (u = .e ∧ ∀ c : A, ¬ IsCl c)
def ClNext (c : A) (u : Cst A) : Prop := (∃ d, u = .cl d ∧ ClSucc c d) ∨ (u = .e ∧ ClMax c)
/-- The order of the occurrences of a clause: lexicographic on (variable, sign). -/
def OLt (x : A) (n : Bool) (x' : A) (n' : Bool) : Prop :=
  x < x' ∨ (x = x' ∧ n = false ∧ n' = true)
def OcFirst (c x : A) (n : Bool) : Prop :=
  IsOcc c x n ∧ ∀ x' n', IsOcc c x' n' → OLt x' n' x n → False
def OcMax (c x : A) (n : Bool) : Prop :=
  IsOcc c x n ∧ ∀ x' n', IsOcc c x' n' → OLt x n x' n' → False
def OcSucc (c x : A) (n : Bool) (x' : A) (n' : Bool) : Prop :=
  IsOcc c x n ∧ IsOcc c x' n' ∧ OLt x n x' n' ∧
    ∀ w m, IsOcc c w m → OLt x n w m → OLt w m x' n' → False
def OcNext (c x : A) (n : Bool) (u : Cst A) : Prop :=
  (∃ x' n', u = .oc c x' n' ∧ OcSucc c x n x' n') ∨ (u = .cl c ∧ OcMax c x n)
/-- The truth value that the witness of a literal with sign `n` derives (the opposite of
the satisfying one): `z` for a positive literal, `o` for a negative one. -/
def bn (n : Bool) : Cst A := if n then .o else .z

inductive HDb : GFact (Cst A) → Prop
  | st (x : A) : QFirst x → HDb ⟨10, [.s, .var x]⟩
  | st0 (u : Cst A) : NoVar A → ClStart u → HDb ⟨11, [.s, u]⟩
  | qe (x : A) : IsQVar x → ¬ IsQAll x → HDb ⟨12, [.var x, .z, .o]⟩
  | qa (x : A) : IsQVar x → IsQAll x → HDb ⟨13, [.var x, .z, .o]⟩
  | f (x y : A) : QSucc x y → HDb ⟨14, [.var x, .z, .o, .var y]⟩
  | fl (x : A) (u : Cst A) : QLast x → ClStart u → HDb ⟨15, [.var x, .z, .o, u]⟩
  | chkn (c : A) (u : Cst A) : IsCl c → ClNext c u → HDb ⟨16, [.cl c, u]⟩
  | chke : HDb ⟨17, [.e]⟩
  | occf (c x : A) (n : Bool) : OcFirst c x n → HDb ⟨18, [.cl c, .oc c x n]⟩
  | oc (c x : A) (n : Bool) (u : Cst A) : IsOcc c x n → OcNext c x n u →
      HDb ⟨19, [.oc c x n, .var x, bn n, u]⟩
  | ocw (c x : A) (n : Bool) : IsOcc c x n → HDb ⟨20, [.oc c x n, .var x, bn n]⟩
  | cend (c : A) : IsCl c → HDb ⟨21, [.cl c]⟩

open Classical in
noncomputable def cntU (x : A) : ℕ := Set.ncard {y : A | Univ y ∧ QPrec y x}
variable (A) in
noncomputable def cntK : ℕ := Set.ncard {y : A | Univ y}

def headVar : List (Cst A) → Option A
  | .var x :: _ => some x
  | _ => none

open Classical in
noncomputable def hMult (f : GFact (Cst A)) : ℕ :=
  if f.pred = 10 ∨ f.pred = 11 then 1
  else if f.pred = 12 ∨ f.pred = 13 then
    (match headVar f.args with | some x => 2 ^ cntU x | none => 0)
  else if f.pred = 14 ∨ f.pred = 15 then
    (match headVar f.args with
      | some x => 2 ^ (cntU x + if Univ x then 1 else 0) | none => 0)
  else 2 ^ cntK A

variable (A) in
noncomputable def absInst : Inst (Cst A) where
  db := HDb
  ans t := t = [.s]
  inBag := HDb
  mult := hMult

end Defs

end Hard
