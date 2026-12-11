import Mathlib

/-!
# Boundedness of connected linear monadic plain datalog queries

An instance is a plain (atemporal) datalog query `(π, G)`: a finite program `π`
(a list of rules) together with a goal predicate `G`.  It is a yes-instance iff
the query is well formed as a *connected linear monadic plain datalog query*
(paper, Section 2.1) and the query is *bounded* (predicate boundedness).

Relation symbols, variables and database objects are all represented by
natural numbers.
-/

namespace Problem

/-- An atom `R(Z₁, …, Zₘ)`: a relation symbol applied to a list of arguments.
In rules the arguments are variables; in databases they are objects (constants). -/
structure Atom where
  pred : ℕ
  args : List ℕ
  deriving DecidableEq, Repr

/-- A plain datalog rule `C(X) ← R₁(U₁) ∧ ⋯ ∧ Rₛ(Uₛ)` (no temporal operators). -/
structure Rule where
  head : Atom
  body : List Atom
  deriving DecidableEq, Repr

/-- An instance: a plain datalog program `π` (a finite list of rules) and a goal
predicate `G`. -/
structure Instance where
  rules : List Rule
  goal : ℕ
  deriving DecidableEq, Repr

/-! ## Size -/

/-- Length of the binary representation of a natural number (at least one bit). -/
def bits (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of an atom: its relation symbol plus each of its arguments, each written
in binary. -/
def atomSize (a : Atom) : ℕ := bits a.pred + (a.args.map bits).sum

/-- Size of a rule: the sizes of its head and of all its body atoms. -/
def ruleSize (r : Rule) : ℕ := atomSize r.head + (r.body.map atomSize).sum

/-- Size of an instance: the number of symbols needed to write the program down
(every relation-symbol and variable occurrence counted by the length of its
binary name), plus the goal predicate. -/
def size (I : Instance) : ℕ := (I.rules.map ruleSize).sum + bits I.goal

/-! ## Syntax: schema of a program -/

/-- `R ∈ IDB(π)`: `R` occurs in the head of some rule. -/
def IsIDB (P : List Rule) (R : ℕ) : Prop := ∃ r ∈ P, r.head.pred = R

/-- `R ∈ EDB(π)`: `R` occurs in the program (in a rule body) but in no rule head. -/
def IsEDB (P : List Rule) (R : ℕ) : Prop :=
  (∃ r ∈ P, ∃ b ∈ r.body, b.pred = R) ∧ ¬ IsIDB P R

/-- All atoms occurring in the program (heads and bodies). -/
def programAtoms (P : List Rule) : List Atom := P.flatMap (fun r => r.head :: r.body)

/-- Each relation symbol is used with a single arity throughout the program, so
that the program is over a relational schema. -/
def ConsistentArities (P : List Rule) : Prop :=
  ∀ a ∈ programAtoms P, ∀ b ∈ programAtoms P, a.pred = b.pred → a.args.length = b.args.length

/-- All variables of the head appear in the body. -/
def RuleSafe (r : Rule) : Prop := ∀ v ∈ r.head.args, ∃ b ∈ r.body, v ∈ b.args

/-- A rule is monadic if the arity of its head is 1. -/
def RuleMonadic (r : Rule) : Prop := r.head.args.length = 1

/-- A rule is linear if its body contains at most one IDB atom. -/
def RuleLinear (P : List Rule) (r : Rule) : Prop :=
  ∀ a ∈ r.body, ∀ b ∈ r.body, IsIDB P a.pred → IsIDB P b.pred → a = b

/-- Edge relation of the Gaifman graph of a rule body: two variables are adjacent
if they appear in the same atom. -/
def GaifmanAdj (body : List Atom) (u v : ℕ) : Prop := ∃ a ∈ body, u ∈ a.args ∧ v ∈ a.args

/-- The variables (nodes of the Gaifman graph) of a rule body. -/
def bodyVars (body : List Atom) : List ℕ := body.flatMap (·.args)

/-- A rule body is connected if its Gaifman graph is connected. -/
def RuleConnected (r : Rule) : Prop :=
  ∀ u ∈ bodyVars r.body, ∀ v ∈ bodyVars r.body, Relation.ReflTransGen (GaifmanAdj r.body) u v

/-- `(π, G)` is a connected linear monadic plain datalog query: every rule is safe,
monadic, linear and connected, relation symbols have consistent arities, and the
goal `G` is an IDB predicate of `π`. -/
def WellFormed (I : Instance) : Prop :=
  ConsistentArities I.rules ∧
  (∀ r ∈ I.rules, RuleSafe r ∧ RuleMonadic r ∧ RuleLinear I.rules r ∧ RuleConnected r) ∧
  IsIDB I.rules I.goal

/-! ## Semantics -/

/-- A database is a finite set of ground atoms. -/
abbrev Database := Finset Atom

/-- `D` is a database over `EDB(π)`: every atom of `D` uses an EDB relation of `π`
with the arity it has in `π`. -/
def IsDatabaseOver (P : List Rule) (D : Database) : Prop :=
  ∀ a ∈ D, IsEDB P a.pred ∧ ∃ b ∈ programAtoms P, b.pred = a.pred ∧ b.args.length = a.args.length

/-- `Δ_D`, the set of objects occurring in `D`. -/
def domain (D : Database) : Set ℕ := {d | ∃ a ∈ D, d ∈ a.args}

/-- Instantiation of an atom by an assignment of objects to variables. -/
def ground (ν : ℕ → ℕ) (a : Atom) : Atom := ⟨a.pred, a.args.map ν⟩

/-- `E` satisfies every rule of `π`: for every assignment, if all body atoms hold
then so does the head. -/
def SatisfiesRules (P : List Rule) (E : Set Atom) : Prop :=
  ∀ r ∈ P, ∀ ν : ℕ → ℕ, (∀ b ∈ r.body, ground ν b ∈ E) → ground ν r.head ∈ E

/-- `E` is a model of `π` and `D`: it is an enrichment of `D` (its EDB atoms are
exactly those of `D`, its other atoms are unary IDB atoms over `Δ_D`) and it
satisfies all rules of `π`. -/
def IsModel (P : List Rule) (D : Database) (E : Set Atom) : Prop :=
  (∀ a : Atom, IsEDB P a.pred → (a ∈ E ↔ a ∈ D)) ∧
  (∀ a ∈ E, ¬ IsEDB P a.pred → IsIDB P a.pred ∧ ∃ d ∈ domain D, a.args = [d]) ∧
  SatisfiesRules P E

/-- `D, π ⊨ C(d)`: `C(d)` belongs to every model of `π` and `D` (certain answer). -/
def Entails (P : List Rule) (D : Database) (C d : ℕ) : Prop :=
  ∀ E : Set Atom, IsModel P D E → (⟨C, [d]⟩ : Atom) ∈ E

/-- The IDB atoms derived in at most `k` rounds of bottom-up (naive) evaluation of
`π` on `D`: stage `0` is empty, and stage `k+1` consists of the heads of all rule
instances whose body atoms belong to `D` or to stage `k`. -/
def stage (P : List Rule) (D : Database) : ℕ → Set Atom
  | 0 => ∅
  | k + 1 => {a | ∃ r ∈ P, ∃ ν : ℕ → ℕ,
      (∀ b ∈ r.body, ground ν b ∈ (↑D ∪ stage P D k : Set Atom)) ∧ a = ground ν r.head}

/-- Predicate boundedness of the query `(π, G)`: there is a constant `N` such that,
over every database `D` over `EDB(π)`, every certain answer `G(d)` is already
derived within `N` stages of bottom-up evaluation. -/
def Bounded (P : List Rule) (G : ℕ) : Prop :=
  ∃ N : ℕ, ∀ D : Database, IsDatabaseOver P D →
    ∀ d : ℕ, Entails P D G d → (⟨G, [d]⟩ : Atom) ∈ stage P D N

/-- Yes-instances: connected linear monadic plain datalog queries that are bounded. -/
def IsYes (I : Instance) : Prop := WellFormed I ∧ Bounded I.rules I.goal

end Problem
