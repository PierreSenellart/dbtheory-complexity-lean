import Mathlib

/-!
# Model checking of linear Boolean FC-Datalog, with the word fixed (expression complexity)

Problem: given a Boolean FC-Datalog program `P` and a word `w`, is `w ∈ L(P)`?
restricted to linear programs. The word `w` (over a fixed finite alphabet `Σ`) is the
fixed part `Param`; the program `P` is the measured input `Instance`.

Encoding conventions:
* the terminal alphabet is `Σ = {0, …, k-1}` (letters are natural numbers `< k`);
* the countably infinite set of variables `Ξ` is `ℕ` (kept disjoint from `Σ` by the
  constructor tags of `Sym`);
* relation symbols are natural numbers.
-/

namespace Problem

/-! ## The fixed part -/

/-- The fixed part of the input: a finite alphabet `Σ = {0, …, alphabetSize - 1}` and
the word `w ∈ Σ*` that defines the universe. -/
structure Param : Type where
  alphabetSize : ℕ
  word : List (Fin alphabetSize)

/-- The word `w` of a parameter, with its letters viewed as natural numbers. -/
def Param.w (p : Param) : List ℕ := p.word.map Fin.val

/-! ## Syntax of FC-Datalog programs -/

/-- A symbol of a pattern `α ∈ (Σ ∪ Ξ)*`: a terminal or a variable. -/
inductive Sym : Type
  | term (a : ℕ)
  | var (x : ℕ)
  deriving DecidableEq

/-- An FC-Datalog atom: a pattern equation `x ≐ α` (with `x ∈ Ξ`, `α ∈ (Σ ∪ Ξ)*`),
or a relation atom `R(y₁, …, yₙ)` with variables `yᵢ ∈ Ξ`. -/
inductive Atom : Type
  | eq (x : ℕ) (α : List Sym)
  | rel (R : ℕ) (args : List ℕ)

/-- A rule `R(x₁, …, x_{ar(R)}) ← φ₁, …, φₘ`. -/
structure Rule : Type where
  headRel : ℕ
  headArgs : List ℕ
  body : List Atom

/-- An FC-Datalog program `P = (u, R, Φ)`: the universe variable `u`, the finite set `R` of
relation symbols given as a list of pairs (symbol, arity), the distinguished output symbol
`Ans`, and the finite set `Φ` of rules, given as a list. -/
structure Program : Type where
  univVar : ℕ
  relations : List (ℕ × ℕ)
  ans : ℕ
  rules : List Rule

/-- The measured part of the input: an FC-Datalog program. -/
abbrev Instance : Type := Program

/-! ## Size -/

/-- Length of the binary representation of a natural number (`0` has length `1`). -/
def numSize (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a pattern symbol: one unit plus the binary length of its index. -/
def Sym.size : Sym → ℕ
  | .term a => 1 + numSize a
  | .var x => 1 + numSize x

/-- Size of an atom. -/
def Atom.size : Atom → ℕ
  | .eq x α => 1 + numSize x + (α.map Sym.size).sum
  | .rel R ys => 1 + numSize R + (ys.map numSize).sum

/-- Size of a rule. -/
def Rule.size (ρ : Rule) : ℕ :=
  1 + numSize ρ.headRel + (ρ.headArgs.map numSize).sum + (ρ.body.map Atom.size).sum

/-- Size of a program: the total length of its encoding, every symbol, variable, letter and
arity being written in binary. -/
def size (P : Instance) : ℕ :=
  1 + numSize P.univVar + (P.relations.map fun p => numSize p.1 + numSize p.2).sum
    + numSize P.ans + (P.rules.map Rule.size).sum

/-! ## Well-formedness -/

/-- The variables of a pattern. -/
def patVars (α : List Sym) : List ℕ :=
  α.filterMap fun s => match s with
    | .var y => some y
    | .term _ => none

/-- `Var(φ)`: for `x ≐ α` it is `{x} ∪ Var(α)`, for `R(y₁, …, yₙ)` it is `{y₁, …, yₙ}`. -/
def Atom.vars : Atom → List ℕ
  | .eq x α => x :: patVars α
  | .rel _ ys => ys

/-- Conditions on a single atom of a rule body: terminals belong to `Σ = {0, …, k-1}`, and
relation atoms use a declared relation symbol with the right number of arguments. -/
def AtomWF (k : ℕ) (rels : List (ℕ × ℕ)) : Atom → Prop
  | .eq _ α => ∀ a, Sym.term a ∈ α → a < k
  | .rel R ys => (R, ys.length) ∈ rels

/-- `P` is a Boolean FC-Datalog program over the alphabet `{0, …, k-1}` (Definition 2.1):
every relation symbol has exactly one arity, `Ans ∈ R` with `ar(Ans) = 0`, and every rule
has a head over a declared symbol with the right arity, a nonempty body of well-formed
atoms, and every head variable occurring in some `Var(φᵢ)`. -/
def IsBooleanProgram (k : ℕ) (P : Program) : Prop :=
  (P.relations.map Prod.fst).Nodup ∧
  (P.ans, 0) ∈ P.relations ∧
  ∀ ρ ∈ P.rules,
    (ρ.headRel, ρ.headArgs.length) ∈ P.relations ∧
    ρ.body ≠ [] ∧
    (∀ x ∈ ρ.headArgs, ∃ φ ∈ ρ.body, x ∈ φ.vars) ∧
    ∀ φ ∈ ρ.body, AtomWF k P.relations φ

/-! ## Linearity (Definition 3.2) -/

/-- `R ⇝ R'`: some rule has head relation symbol `R` and a relation atom with symbol `R'`
in its body. -/
def DependsOn (P : Program) (R R' : ℕ) : Prop :=
  ∃ ρ ∈ P.rules, ρ.headRel = R ∧ ∃ ys, Atom.rel R' ys ∈ ρ.body

/-- `R` and `R'` are mutually recursive: `R ⇝⁺ R'` and `R' ⇝⁺ R`. -/
def MutuallyRecursive (P : Program) (R R' : ℕ) : Prop :=
  Relation.TransGen (DependsOn P) R R' ∧ Relation.TransGen (DependsOn P) R' R

/-- The atom is a relation atom whose relation symbol is mutually recursive with `H`. -/
def Atom.IsMutRecWith (P : Program) (H : ℕ) : Atom → Prop
  | .eq _ _ => False
  | .rel R _ => MutuallyRecursive P H R

/-- A rule is linear with respect to `P` if at most one atom (position) of its body has a
relation symbol with which the head relation symbol is mutually recursive. -/
def Rule.IsLinear (P : Program) (ρ : Rule) : Prop :=
  ∀ (i j : ℕ) (hi : i < ρ.body.length) (hj : j < ρ.body.length),
    (ρ.body[i]).IsMutRecWith P ρ.headRel → (ρ.body[j]).IsMutRecWith P ρ.headRel → i = j

/-- `P` is linear if every rule of `P` is linear with respect to `P`. -/
def IsLinear (P : Program) : Prop :=
  ∀ ρ ∈ P.rules, ρ.IsLinear P

/-! ## Semantics -/

/-- The image `θ(α)` of a pattern under a substitution `θ` (terminals are fixed). -/
def applySubst (θ : ℕ → List ℕ) (α : List Sym) : List ℕ :=
  α.flatMap fun s => match s with
    | .term a => [a]
    | .var x => θ x

/-- The relations of `⟦P⟧(w)`, i.e. the least fixed point of the "filling up" process:
`Derived P w R t` holds iff the tuple `t` is in the relation `R`. A tuple `θ(x⃗)` is added
to `R` for every rule `R(x⃗) ← φ₁, …, φₘ` of `P` and every `w`-substitution `θ`
(`θ(u) = w` and `θ(x) ⊑ w` for every variable `x`) with `(w, θ) ⊨ φᵢ` for all `i`. -/
inductive Derived (P : Program) (w : List ℕ) : ℕ → List (List ℕ) → Prop
  | rule (ρ : Rule) (hρ : ρ ∈ P.rules) (θ : ℕ → List ℕ)
      (huniv : θ P.univVar = w)
      (hfactor : ∀ x, θ x <:+: w)
      (heq : ∀ x α, Atom.eq x α ∈ ρ.body →
        θ x = applySubst θ α ∧ θ x <:+: w ∧ applySubst θ α <:+: w)
      (hrelfactor : ∀ R ys, Atom.rel R ys ∈ ρ.body → ∀ y ∈ ys, θ y <:+: w)
      (hrel : ∀ R ys, Atom.rel R ys ∈ ρ.body → Derived P w R (ys.map θ)) :
      Derived P w ρ.headRel (ρ.headArgs.map θ)

/-- `w ∈ L(P)` for a Boolean program: `⟦P⟧(w) = {()}`, i.e. the empty tuple is in `Ans`. -/
def Accepts (P : Program) (w : List ℕ) : Prop :=
  Derived P w P.ans []

/-! ## The decision problems -/

/-- Yes-instances for the fixed word `w` over `Σ = {0, …, k-1}`: the input `P` is a Boolean
FC-Datalog program over `Σ`, it is linear, and `w ∈ L(P)`. -/
def IsYes (p : Param) (P : Instance) : Prop :=
  IsBooleanProgram p.alphabetSize P ∧ IsLinear P ∧ Accepts P p.w

end Problem
