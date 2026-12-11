import Mathlib

/-!
# Model checking for Boolean FC-Datalog (combined complexity)

Input: a Boolean FC-Datalog program `P` and a word `w`.
Question: is `w ∈ L(P)`, i.e. does `⟦P⟧(w) = {()}`?

Terminal symbols, variables and relation symbols are all encoded by natural numbers.
-/

namespace Problem

/-- A terminal symbol (a letter of `Σ`), encoded as a natural number. -/
abbrev Letter := ℕ

/-- A variable from the countably infinite set `Ξ`, encoded as a natural number. -/
abbrev Var := ℕ

/-- A relation symbol, encoded as a natural number. -/
abbrev RelSym := ℕ

/-- A word over `Σ`. -/
abbrev Word := List Letter

/-- A symbol of a pattern: an element of `Σ ∪ Ξ` (the two sets are disjoint). -/
inductive PSym where
  | term (a : Letter)
  | var (x : Var)
  deriving DecidableEq, Repr

/-- A pattern `α ∈ (Σ ∪ Ξ)*`. -/
abbrev Pattern := List PSym

/-- An FC-Datalog atom: either a pattern equation `x ≐ α`, or a relation atom
`R(y₁, …, y_k)` whose arguments are variables. -/
inductive Atom where
  | eq (x : Var) (α : Pattern)
  | rel (R : RelSym) (args : List Var)
  deriving DecidableEq, Repr

/-- An FC-Datalog rule `R(x₁, …, x_k) ← φ₁, …, φ_m`. -/
structure Rule where
  head : RelSym
  headArgs : List Var
  body : List Atom
  deriving DecidableEq, Repr

/-- An FC-Datalog program `P = (u, R, Φ)` (Definition 2.1):
* `univ` is the distinguished universe variable `u`;
* `rels` lists the relation symbols of `R` together with their arities;
* `ans` is the distinguished output relation symbol `Ans`;
* `rules` lists the rules of `Φ`. -/
structure Program where
  univ : Var
  rels : List (RelSym × ℕ)
  ans : RelSym
  rules : List Rule
  deriving DecidableEq, Repr

/-- An instance of the model checking problem: a program and an input word. -/
structure Instance where
  program : Program
  word : Word
  deriving DecidableEq, Repr

/-! ### Syntax -/

/-- `Var(α)`: the variables occurring in a pattern. -/
def patternVars (α : Pattern) : List Var :=
  α.filterMap fun s => match s with
    | .term _ => none
    | .var x => some x

/-- `Var(φ)` for an atom: `{x} ∪ Var(α)` for `x ≐ α`, and `{y₁, …, y_k}` for
`R(y₁, …, y_k)`. -/
def atomVars : Atom → List Var
  | .eq x α => x :: patternVars α
  | .rel _ args => args

/-- `R` is a relation symbol of the program with arity `k`. -/
def Program.HasArity (P : Program) (R : RelSym) (k : ℕ) : Prop :=
  (R, k) ∈ P.rels

/-- A relation atom is well formed when its symbol belongs to `R` and its number of
arguments is the arity of the symbol; pattern equations are always well formed. -/
def Program.AtomWF (P : Program) : Atom → Prop
  | .eq _ _ => True
  | .rel R args => P.HasArity R args.length

/-- Well-formedness of a rule (Definition 2.1): the head symbol is in `R` with the right
arity, the body is nonempty (`m ≥ 1`), every body atom is well formed, and every head
variable occurs in `Var(φᵢ)` for some body atom `φᵢ`. -/
def Program.RuleWF (P : Program) (ρ : Rule) : Prop :=
  P.HasArity ρ.head ρ.headArgs.length ∧
  ρ.body ≠ [] ∧
  (∀ φ ∈ ρ.body, P.AtomWF φ) ∧
  (∀ x ∈ ρ.headArgs, ∃ φ ∈ ρ.body, x ∈ atomVars φ)

/-- `P` is a Boolean FC-Datalog program: every relation symbol has a single arity,
`Ans ∈ R` with `ar(Ans) = 0`, and all rules are well formed. -/
def Program.IsBooleanProgram (P : Program) : Prop :=
  (P.rels.map Prod.fst).Nodup ∧
  P.HasArity P.ans 0 ∧
  ∀ ρ ∈ P.rules, P.RuleWF ρ

/-! ### Semantics -/

/-- A (pattern) substitution, given by its values on variables; it is the identity on
terminals. -/
abbrev Subst := Var → Word

/-- The image `θ(α)` of a pattern under a substitution. -/
def applySubst (θ : Subst) (α : Pattern) : Word :=
  α.flatMap fun s => match s with
    | .term a => [a]
    | .var x => θ x

/-- `θ` is a `w`-substitution: `θ(u) = w` and `θ(x)` is a factor of `w` for every
variable `x`. -/
def IsWSubst (u : Var) (w : Word) (θ : Subst) : Prop :=
  θ u = w ∧ ∀ x, θ x <:+: w

/-- An interpretation of the relation symbols: each symbol is mapped to a set of tuples
of words. -/
abbrev Interp := RelSym → Set (List Word)

/-- `(w, θ) ⊨ φ` relative to the current interpretation `I` of the relation symbols.
For `x ≐ α`: `θ(x) = θ(α)` and both are factors of `w`. For `R(y₁, …, y_k)`:
`(θ(y₁), …, θ(y_k)) ∈ R` and every `θ(yᵢ)` is a factor of `w`. -/
def AtomHolds (w : Word) (I : Interp) (θ : Subst) : Atom → Prop
  | .eq x α => θ x = applySubst θ α ∧ θ x <:+: w ∧ applySubst θ α <:+: w
  | .rel R args => args.map θ ∈ I R ∧ ∀ y ∈ args, θ y <:+: w

/-- One round of the "filling up" process: for each rule `R(x⃗) ← φ₁, …, φ_m` and every
`w`-substitution `θ` with `(w, θ) ⊨ φᵢ` for all `i`, the tuple `θ(x⃗)` is added to `R`. -/
def step (P : Program) (w : Word) (I : Interp) : Interp := fun R =>
  I R ∪ {t | ∃ ρ ∈ P.rules, ρ.head = R ∧ ∃ θ : Subst, IsWSubst P.univ w θ ∧
            (∀ φ ∈ ρ.body, AtomHolds w I θ φ) ∧ t = ρ.headArgs.map θ}

/-- The interpretation after `n` rounds, starting from all relations empty. -/
def stage (P : Program) (w : Word) : ℕ → Interp
  | 0 => fun _ => ∅
  | n + 1 => step P w (stage P w n)

/-- `⟦P⟧(w)`: the content of `Ans` once all relations have stabilized, i.e. the union of
all stages. -/
def eval (P : Program) (w : Word) : Set (List Word) :=
  {t | ∃ n, t ∈ stage P w n P.ans}

/-- `w ∈ L(P)` for a Boolean program: `⟦P⟧(w) = {()}` (Accept), i.e. the empty tuple is
in `Ans`. -/
def Accepts (P : Program) (w : Word) : Prop :=
  [] ∈ eval P w

/-- Yes-instances: `P` is a Boolean FC-Datalog program and `w ∈ L(P)`. -/
def IsYes (I : Instance) : Prop :=
  I.program.IsBooleanProgram ∧ Accepts I.program I.word

/-! ### Size -/

/-- Length of the binary representation of a natural number. -/
def bits (n : ℕ) : ℕ := Nat.log 2 n + 1

def psymSize : PSym → ℕ
  | .term a => bits a
  | .var x => bits x

def atomSize : Atom → ℕ
  | .eq x α => 1 + bits x + (α.map psymSize).sum
  | .rel R args => 1 + bits R + (args.map bits).sum

def ruleSize (ρ : Rule) : ℕ :=
  1 + bits ρ.head + (ρ.headArgs.map bits).sum + (ρ.body.map atomSize).sum

def programSize (P : Program) : ℕ :=
  bits P.univ + (P.rels.map fun p => bits p.1 + bits p.2).sum + bits P.ans +
    (P.rules.map ruleSize).sum

/-- Size of an instance: total binary length of all symbols of the program and of the
word (each letter, variable, relation symbol and arity counted by its binary length),
plus one per rule and per atom. -/
def size (I : Instance) : ℕ :=
  programSize I.program + (I.word.map bits).sum

end Problem
