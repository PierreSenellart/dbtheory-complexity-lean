import Proof.Gadget
import DescriptiveComplexity.Problems.FinSat.Fixpoint

/-!
# The monomial system attached to a FINSAT instance

For an encoded sentence `A` (a `Language.finsat`-structure, finite, linearly ordered), we
describe the CQs ("monomials") over the signature

* `U` (arity `n = |A|`, used as `U(x, …, x)`: the universe of the model),
* `T g` for each node `g` (arity `n`: the environments where `g` holds),
* `Sel κ` for each clause instance `κ = (kind, g, a, b)` (arity `n + 1`: the clause chosen to
  justify `g`, with a witness),
* `R s` for each relation symbol `s` (arity `n`),

whose counts compile the sentence: see `Proof/Compile.lean`. Each monomial is given by a tag
`t : MT` and five indices `ī : Fin 5 → A`; its atoms are given by an atom kind `ak : AK` and a
parameter `b : A`, a relation symbol (`asym`), a variable per argument slot (`aarg`), and
possibly one extra variable (`aext`). Variables are pairs `(role, element)`.
-/

namespace Proof

open DescriptiveComplexity FinSat FirstOrder Language

/-- Kinds of clauses of the truth definition `gstep`. -/
inductive Kind
  | and | or | all | ex | eq | neq | pos | neg
  deriving DecidableEq

/-- Kinds of relation symbols of the compiled signature. -/
inductive SK
  | U | T | Sel (k : Kind) | R
  deriving DecidableEq

/-- Roles of variables. -/
inductive RK
  | X | Y | Y2 | Z | Z0 | W
  deriving DecidableEq

/-- Tags of monomials: `s…` on the small side, `b…` on the big side. -/
inductive MT
  | one | wfA | sRoot | sNode (k : Kind) (c : Bool) | sAnd | sOr | sAll | sEx | sEq | sPos
  | bRoot | bNode1 | bNode2 (k k' : Kind) | bAnd | bOr | bAll | bEx | bEq | bNeq | bPos | bNeg
  deriving DecidableEq

/-- All clause kinds. -/
def allKinds : List Kind := [.and, .or, .all, .ex, .eq, .neq, .pos, .neg]

theorem mem_allKinds (k : Kind) : k ∈ allKinds := by cases k <;> simp [allKinds]

instance : Fintype Kind := Fintype.ofList allKinds mem_allKinds

instance : Fintype SK :=
  Fintype.ofList ([.U, .T, .R] ++ allKinds.map SK.Sel)
    (by intro x; cases x <;> simp [mem_allKinds])

instance : Fintype RK :=
  Fintype.ofList [.X, .Y, .Y2, .Z, .Z0, .W] (by intro x; cases x <;> simp)

/-- All monomial tags. -/
def mtList : List MT :=
  [.one, .wfA, .sRoot, .sAnd, .sOr, .sAll, .sEx, .sEq, .sPos, .bRoot, .bNode1,
      .bAnd, .bOr, .bAll, .bEx, .bEq, .bNeq, .bPos, .bNeg] ++
    (allKinds.flatMap fun k => [MT.sNode k true, MT.sNode k false]) ++
    (allKinds.flatMap fun k => allKinds.map fun k' => MT.bNode2 k k')

instance : Fintype MT :=
  Fintype.ofList mtList
    (by intro x; cases x <;> simp [mtList, mem_allKinds] <;> cases ‹Bool› <;> simp)

/-- Big-side tags. -/
def MT.isBig : MT → Bool
  | .bRoot | .bNode1 | .bNode2 _ _ | .bAnd | .bOr | .bAll | .bEx | .bEq | .bNeq | .bPos
  | .bNeg => true
  | _ => false

/-- Kinds of atoms of a monomial. -/
inductive AK
  | gX | gW | gY | gY2 | gZ | gZ0 | mT | mTc | mSel | mSel2 | mR
  deriving DecidableEq

instance : Fintype AK :=
  Fintype.ofList [.gX, .gW, .gY, .gY2, .gZ, .gZ0, .mT, .mTc, .mSel, .mSel2, .mR]
    (by intro x; cases x <;> simp)

/-- Which atom kinds a monomial tag has. -/
def kinds : MT → AK → Bool
  | .one, _ => false
  | .wfA, ak => ak == .gZ0
  | .sRoot, ak => ak == .gX || ak == .gZ0 || ak == .mT
  | .sNode _ _, ak => ak == .gX || ak == .gY || ak == .gZ0 || ak == .mT || ak == .mSel
  | .sAnd, ak => ak == .gX || ak == .gY || ak == .gZ0 || ak == .mSel || ak == .mTc
  | .sOr, ak => ak == .gX || ak == .gY || ak == .gZ0 || ak == .mSel || ak == .mTc
  | .sAll, ak => ak == .gX || ak == .gY || ak == .gZ || ak == .gZ0 || ak == .mSel || ak == .mTc
  | .sEx, ak => ak == .gX || ak == .gY || ak == .gZ0 || ak == .mSel || ak == .mTc
  | .sEq, ak => ak == .gX || ak == .gY || ak == .gZ0 || ak == .mSel
  | .sPos, ak => ak == .gX || ak == .gY || ak == .gZ0 || ak == .mSel || ak == .mR
  | .bRoot, ak => ak == .gX || ak == .gZ0
  | .bNode1, ak => ak == .gX || ak == .gZ0 || ak == .mT
  | .bNode2 _ _, ak => ak == .gX || ak == .gY || ak == .gY2 || ak == .gZ0 || ak == .mT ||
      ak == .mSel || ak == .mSel2
  | .bAnd, ak => ak == .gX || ak == .gY || ak == .gZ0 || ak == .mSel
  | .bOr, ak => ak == .gX || ak == .gY || ak == .gZ0 || ak == .mSel
  | .bAll, ak => ak == .gX || ak == .gY || ak == .gZ || ak == .gZ0 || ak == .mSel
  | .bEx, ak => ak == .gX || ak == .gY || ak == .gZ0 || ak == .mSel
  | .bEq, ak => ak == .gX || ak == .gY || ak == .gZ0 || ak == .mSel
  | .bNeq, ak => ak == .gX || ak == .gY || ak == .gZ0 || ak == .mSel
  | .bPos, ak => ak == .gX || ak == .gY || ak == .gZ0 || ak == .mSel
  | .bNeg, ak => ak == .gX || ak == .gW || ak == .gY || ak == .gZ0 || ak == .mSel || ak == .mR

/-- The clause kind of the selector atom of a tag. -/
def selKind : MT → Kind
  | .sNode k _ => k
  | .bNode2 k _ => k
  | .sAnd | .bAnd => .and
  | .sOr | .bOr => .or
  | .sAll | .bAll => .all
  | .sEx | .bEx => .ex
  | .sEq | .bEq => .eq
  | .bNeq => .neq
  | .sPos | .bPos => .pos
  | .bNeg => .neg
  | _ => .and

/-- How many indices a tag uses. -/
def MT.arity : MT → ℕ
  | .one | .wfA => 0
  | .sRoot | .bRoot | .bNode1 => 1
  | .sAnd | .sOr | .sPos | .bAnd | .bOr | .bPos | .bNeg => 2
  | .sNode _ _ | .sAll | .sEx | .sEq | .bAll | .bEx | .bEq | .bNeq => 3
  | .bNode2 _ _ => 5

/-- A relation symbol of the compiled signature. -/
inductive Sym (A : Type)
  | U
  | T (g : A)
  | Sel (k : Kind) (g a b : A)
  | R (s : A)
  deriving DecidableEq

/-- Whether a symbol has the extra argument (arity `n + 1`). -/
def Sym.extra {A : Type} : Sym A → Bool
  | .Sel _ _ _ _ => true
  | _ => false

section Data

variable {A : Type} [Language.finsat.Structure A]

/-- Existence of the clause instance `(k, g, a, b)` of the truth definition. -/
def clex : Kind → A → A → A → Prop
  | .and, g, a, b => AndG g ∧ a = g ∧ b = g
  | .or, g, a, b => OrG g ∧ ChildG g a ∧ b = g
  | .all, g, a, b => AllG g ∧ a = g ∧ b = g
  | .ex, g, a, b => ExG g ∧ BindG g a ∧ ChildG g b
  | .eq, g, a, b => EqG g a b
  | .neq, g, a, b => NeqG g a b
  | .pos, g, a, b => PosG g a ∧ b = g
  | .neg, g, a, b => NegG g a ∧ b = g

/-- The atom `g` has an argument at the position `p`. -/
def HasArgAt (g p : A) : Prop := ∃ x, ArgG g p x

open Classical in
/-- The argument of the atom `g` at the position `p` (or `p` itself if there is none). -/
noncomputable def argSel (g p : A) : A :=
  if h : HasArgAt g p then Classical.choose h else p

/-- Existence of a relation symbol. -/
def symex : Sym A → Prop
  | .U => True
  | .T _ => True
  | .Sel k g a b => clex k g a b
  | .R _ => True

variable (a0 : A)

/-- The indices beyond the arity of a tag are padded with `a0`. -/
def Padded (n : ℕ) (ii : Fin 5 → A) : Prop := ∀ j : Fin 5, n ≤ j.val → ii j = a0

/-- Existence of a monomial. -/
def mex : MT → (Fin 5 → A) → Prop
  | .one, ii => Padded a0 0 ii
  | .wfA, ii => IsWF A ∧ Padded a0 0 ii
  | .sRoot, ii | .bRoot, ii => IsWF A ∧ RootG (ii 0) ∧ Padded a0 1 ii
  | .bNode1, ii => IsWF A ∧ Padded a0 1 ii
  | .sNode k _, ii => IsWF A ∧ clex k (ii 0) (ii 1) (ii 2) ∧ Padded a0 3 ii
  | .bNode2 k k', ii => IsWF A ∧ clex k (ii 0) (ii 1) (ii 2) ∧ clex k' (ii 0) (ii 3) (ii 4) ∧
      Padded a0 5 ii
  | .sAnd, ii | .bAnd, ii => IsWF A ∧ clex .and (ii 0) (ii 0) (ii 0) ∧ ChildG (ii 0) (ii 1) ∧
      Padded a0 2 ii
  | .sOr, ii | .bOr, ii => IsWF A ∧ clex .or (ii 0) (ii 1) (ii 0) ∧ Padded a0 2 ii
  | .sAll, ii | .bAll, ii => IsWF A ∧ clex .all (ii 0) (ii 0) (ii 0) ∧ BindG (ii 0) (ii 1) ∧
      ChildG (ii 0) (ii 2) ∧ Padded a0 3 ii
  | .sEx, ii | .bEx, ii => IsWF A ∧ clex .ex (ii 0) (ii 1) (ii 2) ∧ Padded a0 3 ii
  | .sEq, ii | .bEq, ii => IsWF A ∧ clex .eq (ii 0) (ii 1) (ii 2) ∧ Padded a0 3 ii
  | .bNeq, ii => IsWF A ∧ clex .neq (ii 0) (ii 1) (ii 2) ∧ Padded a0 3 ii
  | .sPos, ii | .bPos, ii => IsWF A ∧ clex .pos (ii 0) (ii 1) (ii 0) ∧ Padded a0 2 ii
  | .bNeg, ii => IsWF A ∧ clex .neg (ii 0) (ii 1) (ii 0) ∧ Padded a0 2 ii

/-- Existence of the atom `(ak, b)` of the monomial `(t, ī)` (assuming the monomial exists). -/
def aex (t : MT) (ak : AK) (ii : Fin 5 → A) (b : A) : Prop :=
  kinds t ak = true ∧
  match ak with
  | .gX => (t = .sEq ∨ t = .bNeq) → (b ≠ ii 2 ∨ ii 1 = ii 2)
  | .gW => ¬ HasArgAt (ii 0) b
  | _ => b = a0

/-- The relation symbol of an atom. -/
def asym (t : MT) (ak : AK) (ii : Fin 5 → A) : Sym A :=
  match ak with
  | .gX | .gW | .gY | .gY2 | .gZ | .gZ0 => .U
  | .mT => .T (ii 0)
  | .mTc => if t = .sAll ∨ t = .sEx then .T (ii 2) else .T (ii 1)
  | .mSel =>
    match t with
    | .sNode k _ | .bNode2 k _ => .Sel k (ii 0) (ii 1) (ii 2)
    | .sAnd | .bAnd | .sAll | .bAll => .Sel (selKind t) (ii 0) (ii 0) (ii 0)
    | .sOr | .bOr | .sPos | .bPos | .bNeg => .Sel (selKind t) (ii 0) (ii 1) (ii 0)
    | _ => .Sel (selKind t) (ii 0) (ii 1) (ii 2)
  | .mSel2 =>
    match t with
    | .bNode2 _ k' => .Sel k' (ii 0) (ii 3) (ii 4)
    | _ => .U
  | .mR => .R (ii 1)

open Classical in
/-- The variable at the argument slot `p` of an atom. -/
noncomputable def aarg (t : MT) (ak : AK) (ii : Fin 5 → A) (b p : A) : RK × A :=
  match ak with
  | .gX => (.X, b)
  | .gW => (.W, b)
  | .gY => (.Y, a0)
  | .gY2 => (.Y2, a0)
  | .gZ => (.Z, a0)
  | .gZ0 => (.Z0, a0)
  | .mT | .mSel2 => (.X, p)
  | .mTc =>
    if t = .sAll then (if p = ii 1 then (.Z, a0) else (.X, p))
    else if t = .sEx then (if p = ii 1 then (.Y, a0) else (.X, p))
    else (.X, p)
  | .mSel =>
    if t = .sEq ∨ t = .bNeq then (if p = ii 2 then (.X, ii 1) else (.X, p)) else (.X, p)
  | .mR =>
    if t = .bNeg then (if HasArgAt (ii 0) p then (.X, argSel (ii 0) p) else (.W, p))
    else (.X, argSel (ii 0) p)

/-- The extra variable of an atom, if any. -/
def aext (ak : AK) : Option (RK × A) :=
  match ak with
  | .mSel => some (.Y, a0)
  | .mSel2 => some (.Y2, a0)
  | _ => none

variable (els : List A) (rn : Sym A → ℕ)

/-- The abstract atom of kind `ak` and parameter `b` of the monomial `(t, ī)`. -/
noncomputable def mkAtom (t : MT) (ak : AK) (ii : Fin 5 → A) (b : A) : AAtom (RK × A) :=
  ⟨rn (asym t ak ii), els.map (fun p => .var (aarg a0 t ak ii b p)) ++
    ((aext a0 ak).map ATerm.var).toList⟩

/-- The atoms of the monomial `(t, ī)`. -/
def mono (t : MT) (ii : Fin 5 → A) : Set (AAtom (RK × A)) :=
  {α | ∃ ak b, aex a0 t ak ii b ∧ α = mkAtom a0 els rn t ak ii b}

end Data

end Proof
