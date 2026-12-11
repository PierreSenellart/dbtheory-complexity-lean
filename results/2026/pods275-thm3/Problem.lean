import Mathlib

/-!
# The problem of Theorem 3 (Marcinkowski, Ostropolski-Nalewaja)

For a fixed rational `ε > 0`: given two Boolean conjunctive queries `βs` and `βb`
(over a relational signature with constants, among them the two special constants
♀ (Venus) and ♂ (Mars)), does `(1 + ε) · βs ≤∀^nt βb` hold, i.e. does
`(1 + ε) · (βs ➋ D) ≤ βb ➋ D` hold for every finite non-trivial structure `D`
(a structure in which `♂ ≠ ♀`)?  Here `β ➋ D = |Hom(β, D)|` is the bag-semantics
value of the Boolean CQ `β` on `D`.
-/

namespace Problem

/-- Constants of the signature: the two special constants ♀ (Venus) and ♂ (Mars),
and further constants named by natural numbers. -/
inductive Const where
  | venus : Const
  | mars : Const
  | named : ℕ → Const
  deriving DecidableEq

/-- A term of a query: a (first-order, existentially quantified) variable named by a
natural number, or a constant. -/
inductive Term where
  | var : ℕ → Term
  | const : Const → Term
  deriving DecidableEq

/-- An atomic formula `R(t₁, …, tₖ)`: a relation symbol named by a natural number and
the list of its arguments. -/
structure Atom where
  rel : ℕ
  args : List Term
  deriving DecidableEq

/-- A Boolean conjunctive query: the conjunction of its atoms, all variables being
existentially quantified. -/
abbrev CQ := List Atom

/-- An instance: the "small" query `βs` and the "big" query `βb`. -/
structure Instance where
  βs : CQ
  βb : CQ

/-- The fixed part: a rational number `ε > 0`. -/
def Param : Type := {ε : ℚ // 0 < ε}

/-- Length of the binary representation of a natural number (`0` has length `1`). -/
def bits (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a term. -/
def Term.size : Term → ℕ
  | .var x => 1 + bits x
  | .const .venus => 1
  | .const .mars => 1
  | .const (.named c) => 1 + bits c

/-- Size of an atom: the relation symbol plus its arguments. -/
def Atom.size (a : Atom) : ℕ := 1 + bits a.rel + (a.args.map Term.size).sum

/-- Size of a CQ: the sum of the sizes of its atoms. -/
def CQ.size (q : CQ) : ℕ := 1 + (q.map Atom.size).sum

/-- Size of an instance. -/
def size (I : Instance) : ℕ := CQ.size I.βs + CQ.size I.βb

/-- The variables of a term (as a list). -/
def Term.vars : Term → List ℕ
  | .var x => [x]
  | .const _ => []

/-- `var(β)`: the set of all variables occurring in the CQ `β`. -/
def CQ.vars (q : CQ) : Finset ℕ :=
  (q.flatMap fun a => a.args.flatMap Term.vars).toFinset

/-- A finite structure: a finite domain `Fin n`, an interpretation of every constant,
and a finite set of facts `R(a₁, …, aₖ)` (relation name and tuple of elements). -/
structure Str where
  n : ℕ
  const : Const → Fin n
  facts : Finset (ℕ × List (Fin n))

/-- A structure is non-trivial if `♂ ≠ ♀` holds in it. -/
def Str.NonTrivial (D : Str) : Prop := D.const .mars ≠ D.const .venus

/-- Value of a term under a map `h` from a set `vs` of variables to the domain.
(Variables outside `vs` are sent to the interpretation of ♀; this case does not arise
when `vs` contains all variables of the query.) -/
def Term.eval (D : Str) (vs : Finset ℕ) (h : vs → Fin D.n) : Term → Fin D.n
  | .var x => if hx : x ∈ vs then h ⟨x, hx⟩ else D.const .venus
  | .const c => D.const c

/-- `h : var(β) → V(D)` is a homomorphism from the canonical structure of `β` to `D`:
every atom of `β` is mapped to a fact of `D` (constants being mapped to their
interpretation). -/
def IsHom (q : CQ) (D : Str) (h : q.vars → Fin D.n) : Prop :=
  ∀ a ∈ q, (a.rel, a.args.map (Term.eval D q.vars h)) ∈ D.facts

/-- `β ➋ D = |Hom(β, D)|`. -/
noncomputable def CQ.apply (q : CQ) (D : Str) : ℕ :=
  Nat.card {h : q.vars → Fin D.n // IsHom q D h}

/-- The two queries form CQs over a common relational signature: each relation symbol
is used with a single arity. -/
def WellFormed (I : Instance) : Prop :=
  ∀ a ∈ I.βs ++ I.βb, ∀ b ∈ I.βs ++ I.βb, a.rel = b.rel → a.args.length = b.args.length

/-- Yes-instances for the parameter `ε`: `(1 + ε) · βs ≤∀^nt βb`, i.e.
`(1 + ε) · (βs ➋ D) ≤ βb ➋ D` for every non-trivial structure `D`. -/
def IsYes (ε : Param) (I : Instance) : Prop :=
  WellFormed I ∧
    ∀ D : Str, D.NonTrivial →
      (1 + ε.val) * ((I.βs.apply D : ℕ) : ℚ) ≤ ((I.βb.apply D : ℕ) : ℚ)

end Problem
