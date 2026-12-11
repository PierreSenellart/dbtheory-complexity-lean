import Mathlib

/-!
# Model checking for linear FC-Datalog (combined complexity)

Input: a Boolean FC-Datalog program `P` and a word `w` (both are input).
Question: is `P` a (well-formed, Boolean) linear FC-Datalog program with `w ∈ L(P)`?

Terminal symbols, variables and relation symbols are all encoded by natural numbers.
-/

namespace Problem

/-- A word over the terminal alphabet; terminals are encoded as natural numbers. -/
abbrev Word := List ℕ

/-- A symbol of a pattern: either a terminal `a ∈ Σ` or a variable `x ∈ Ξ`. -/
inductive Sym where
  | term (a : ℕ)
  | var (x : ℕ)
  deriving DecidableEq, Repr

/-- A pattern `α ∈ (Σ ∪ Ξ)*`. -/
abbrev Pattern := List Sym

/-- An FC-Datalog atom: either a pattern equation `x ≐ α` (with `x ∈ Ξ`) or a relation atom
`R(y₁, …, yₖ)` with variables `yᵢ ∈ Ξ`. -/
inductive Atom where
  | eq (x : ℕ) (α : Pattern)
  | rel (R : ℕ) (args : List ℕ)
  deriving DecidableEq, Repr

/-- An FC-Datalog rule `R(x₁, …, xₖ) ← φ₁, …, φₘ`. -/
structure Rule where
  headRel : ℕ
  headArgs : List ℕ
  body : List Atom
  deriving DecidableEq, Repr

/-- An FC-Datalog program `P = (u, R, Φ)`, together with the name of the distinguished output
relation symbol `Ans`. `relations` lists the pairs `(R, ar(R))`. -/
structure Program where
  univ : ℕ
  relations : List (ℕ × ℕ)
  ans : ℕ
  rules : List Rule
  deriving DecidableEq, Repr

/-- An instance of the model checking problem: a program and a word. -/
structure Instance where
  program : Program
  word : Word
  deriving DecidableEq, Repr

/-! ## Syntax -/

/-- Variables of a pattern, `Var(α)`. -/
def patternVars (α : Pattern) : List ℕ :=
  α.flatMap fun s => match s with
    | .term _ => []
    | .var x => [x]

/-- `Var(φ)`: `{x} ∪ Var(α)` for `x ≐ α`, and `{y₁, …, yₖ}` for `R(y₁, …, yₖ)`. -/
def Atom.vars : Atom → List ℕ
  | .eq x α => x :: patternVars α
  | .rel _ ys => ys

/-- `V`, the set of variables occurring in the body of a rule. -/
def Rule.bodyVars (r : Rule) : List ℕ :=
  r.body.flatMap Atom.vars

/-- The relation symbol `R` is declared in the program with arity `k`. -/
def Program.HasArity (P : Program) (R k : ℕ) : Prop :=
  (R, k) ∈ P.relations

/-- Well-formedness of a rule with respect to a program (Definition 2.1): the head relation
symbol is declared with arity equal to the number of head arguments, the body is nonempty,
every head variable occurs in `Var(φᵢ)` for some body atom `φᵢ`, and every relation atom of the
body uses a declared relation symbol with the right number of arguments. -/
def Rule.WellFormed (P : Program) (r : Rule) : Prop :=
  P.HasArity r.headRel r.headArgs.length ∧
  r.body ≠ [] ∧
  (∀ x ∈ r.headArgs, ∃ φ ∈ r.body, x ∈ φ.vars) ∧
  (∀ R ys, Atom.rel R ys ∈ r.body → P.HasArity R ys.length)

/-- `P` is a Boolean FC-Datalog program (Definition 2.1): every relation symbol has a single
arity, `Ans ∈ R` with `ar(Ans) = 0`, and every rule is well formed. -/
def Program.WellFormedBoolean (P : Program) : Prop :=
  (P.relations.map Prod.fst).Nodup ∧
  P.HasArity P.ans 0 ∧
  ∀ r ∈ P.rules, r.WellFormed P

/-! ## Linearity (Definition 3.2 / 3.4) -/

/-- `R ⇝ R'`: some rule has head relation symbol `R` and `R'` appears in its body. -/
def Program.Calls (P : Program) (R R' : ℕ) : Prop :=
  ∃ r ∈ P.rules, r.headRel = R ∧ ∃ ys, Atom.rel R' ys ∈ r.body

/-- `R` and `R'` are mutually recursive: `R ⇝⁺ R'` and `R' ⇝⁺ R`. -/
def Program.MutuallyRecursive (P : Program) (R R' : ℕ) : Prop :=
  Relation.TransGen P.Calls R R' ∧ Relation.TransGen P.Calls R' R

/-- The atom is a relation atom whose relation symbol is mutually recursive with `H`. -/
def Program.IsRecursiveAtom (P : Program) (H : ℕ) : Atom → Prop
  | .eq _ _ => False
  | .rel R _ => P.MutuallyRecursive H R

/-- A rule is linear: at most one atom (position) of its body has a relation symbol with which
the head relation symbol is mutually recursive. -/
def Program.RuleLinear (P : Program) (r : Rule) : Prop :=
  ∀ (i j : ℕ) (hi : i < r.body.length) (hj : j < r.body.length),
    P.IsRecursiveAtom r.headRel r.body[i] → P.IsRecursiveAtom r.headRel r.body[j] → i = j

/-- A program is linear if every one of its rules is linear. -/
def Program.Linear (P : Program) : Prop :=
  ∀ r ∈ P.rules, P.RuleLinear r

/-! ## Semantics -/

/-- The image `θ(α)` of a pattern under a substitution given by its values on variables
(terminals are mapped to themselves). -/
def applySubst (θ : ℕ → Word) (α : Pattern) : Word :=
  α.flatMap fun s => match s with
    | .term a => [a]
    | .var x => θ x

/-- `Derives P w R t`: the tuple `t` of factors of `w` belongs to the relation `R` of the
structure `⟦P⟧(w)`, i.e. to the least fixed point obtained by repeatedly applying the rules.
A tuple is added to `R` by a rule `R(x⃗) ← φ₁, …, φₘ` and a `w`-substitution `θ`
(`θ(u) = w` and `θ(x) ⊑ w` for every `x ∈ V`) such that `(w, θ) ⊨ φᵢ` for all `i`. -/
inductive Derives (P : Program) (w : Word) : ℕ → List Word → Prop
  | rule (r : Rule) (θ : ℕ → Word) :
      r ∈ P.rules →
      θ P.univ = w →
      (∀ x ∈ r.bodyVars, θ x <:+: w) →
      (∀ x α, Atom.eq x α ∈ r.body →
        θ x = applySubst θ α ∧ θ x <:+: w ∧ applySubst θ α <:+: w) →
      (∀ R ys, Atom.rel R ys ∈ r.body → ∀ y ∈ ys, θ y <:+: w) →
      (∀ R ys, Atom.rel R ys ∈ r.body → Derives P w R (ys.map θ)) →
      Derives P w r.headRel (r.headArgs.map θ)

/-- `w ∈ L(P)` for a Boolean program: `⟦P⟧(w) = {()}`. -/
def Accepts (P : Program) (w : Word) : Prop :=
  Derives P w P.ans []

/-- Yes-instances: `P` is a Boolean linear FC-Datalog program and `w ∈ L(P)`. -/
def IsYes (I : Instance) : Prop :=
  I.program.WellFormedBoolean ∧ I.program.Linear ∧ Accepts I.program I.word

/-! ## Size -/

/-- Length of the binary representation of a natural number. -/
def numSize (n : ℕ) : ℕ := Nat.log 2 n + 1

def Sym.size : Sym → ℕ
  | .term a => 1 + numSize a
  | .var x => 1 + numSize x

def Atom.size : Atom → ℕ
  | .eq x α => 1 + numSize x + (α.map Sym.size).sum
  | .rel R ys => 1 + numSize R + (ys.map numSize).sum

def Rule.size (r : Rule) : ℕ :=
  1 + numSize r.headRel + (r.headArgs.map numSize).sum + (r.body.map Atom.size).sum

def Program.size (P : Program) : ℕ :=
  numSize P.univ + numSize P.ans +
    (P.relations.map fun p => numSize p.1 + numSize p.2).sum +
    (P.rules.map Rule.size).sum

/-- Size of an instance: size of the program plus size of the word (each letter counted by
the binary length of its code). -/
def size (I : Instance) : ℕ :=
  I.program.size + (I.word.map numSize).sum + 1

end Problem
