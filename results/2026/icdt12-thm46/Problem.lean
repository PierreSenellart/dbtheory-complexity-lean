import Mathlib

/-!
# The bounded missing answer repair problem `MA^PJ_bound` over a fixed schema

Formalization of the family of decision problems of Theorem 4.6, item 1 of
"The Complexity of Finding Missing Answer Repairs" (Comer, Tannen):
the problem `MA^PJ_bound` (Definition 3.2, item 2, with `L = PJ`), where the
EDB schema `Σ` is fixed and contains a unary and a binary relation symbol.

Encoding conventions:
* the relation symbols of a schema `Σ` are the indices `0, …, Σ.length - 1` of a
  list of arities; symbol `R` has arity `Σ[R]`;
* constants (`Dom`) and variables (`Var`) are both encoded by natural numbers;
  they are never mixed, since PJ queries contain no constants;
* a fact `R(c₁, …, cₖ)` is a pair `(R, [c₁, …, cₖ])`;
* an atom `R(x₁, …, xₖ)` of a query body is a pair `(R, [x₁, …, xₖ])`.
-/

namespace Problem

/-- A finite EDB schema `Σ`: the list of the arities of its relation symbols
(symbol `i` has arity `arities[i]`), restricted, as in Theorem 4.6, to schemas
containing a unary and a binary relation symbol. -/
structure Param : Type where
  arities : List ℕ
  hasUnary : 1 ∈ arities
  hasBinary : 2 ∈ arities

/-- A fact `R(c₁, …, cₖ)`: a relation symbol (index into the schema) and a tuple
of constants. -/
abbrev Fact : Type := ℕ × List ℕ

/-- A relational atom `R(x₁, …, xₖ)`: a relation symbol (index into the schema)
and a tuple of variables. -/
abbrev Atom : Type := ℕ × List ℕ

/-- A conjunctive query given by a single rule `ans(head) :- body`, where the
head is a tuple of variables and the body is a list of extensional atoms over
variables only. -/
structure Query : Type where
  head : List ℕ
  body : List Atom
  deriving DecidableEq

/-- An input `⟨Q, I, a, k⟩` of `MA^PJ_bound`: a query, a database instance (a
finite set of facts, given as a list), a tuple of constants, and a size bound. -/
structure Instance : Type where
  query : Query
  db : List Fact
  tuple : List ℕ
  bound : ℕ
  deriving DecidableEq

/-! ### Size -/

/-- Length of the binary representation of a natural number (`0` has length 1). -/
def bitLength (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a list of numbers: the binary lengths of its entries, plus one unit
per entry and one for the list itself (delimiters). -/
def natListSize (l : List ℕ) : ℕ := (l.map fun n => bitLength n + 1).sum + 1

/-- Size of a fact or atom: its relation symbol index and its tuple. -/
def pairSize (p : ℕ × List ℕ) : ℕ := bitLength p.1 + natListSize p.2 + 1

/-- Size of a list of facts or atoms. -/
def pairListSize (l : List (ℕ × List ℕ)) : ℕ := (l.map pairSize).sum + 1

/-- Size of a query: its head and its body. -/
def querySize (q : Query) : ℕ := natListSize q.head + pairListSize q.body

/-- Size of an input `⟨Q, I, a, k⟩`, with every number written in binary. -/
def size (x : Instance) : ℕ :=
  querySize x.query + pairListSize x.db + natListSize x.tuple + bitLength x.bound

/-! ### Semantics -/

/-- A fact (or atom) `R(t₁, …, tₖ)` is well-typed for the schema `Σ` if `R` is a
relation symbol of `Σ` and `k = arity(R)`. -/
def WellTyped (Sig : Param) (f : ℕ × List ℕ) : Prop :=
  ∃ h : f.1 < Sig.arities.length, f.2.length = Sig.arities[f.1]

/-- A database instance over `Σ`: every fact is well-typed. -/
def IsDatabase (Sig : Param) (I : List Fact) : Prop :=
  ∀ f ∈ I, WellTyped Sig f

/-- The query is a PJ query over `Σ`, i.e. a selection-free conjunctive query:
* each body atom is an extensional atom of `Σ` with the right arity;
* no atom (body atoms and head atom) contains a duplicate variable
  (no constants and no equality atoms occur, by construction of `Query`);
* the rule is safe: every head variable occurs in the body. -/
def IsPJ (Sig : Param) (Q : Query) : Prop :=
  (∀ α ∈ Q.body, WellTyped Sig α ∧ α.2.Nodup) ∧
  Q.head.Nodup ∧
  (∀ x ∈ Q.head, ∃ α ∈ Q.body, x ∈ α.2)

/-- `a ∈ Q(J)`: there is an assignment `g : Var → Dom` with `g(head) = a` and
`g(α) ∈ J` for every body atom `α`. -/
def InAnswer (Q : Query) (J : Finset Fact) (a : List ℕ) : Prop :=
  ∃ g : ℕ → ℕ, Q.head.map g = a ∧ ∀ α ∈ Q.body, (α.1, α.2.map g) ∈ J

/-- An update `U = (Ins, Del)` for `I` (Definition 3.1): `Ins` is a finite set of
facts over `Σ` not in `I`, and `Del ⊆ I`. -/
def IsUpdate (Sig : Param) (I : Finset Fact) (Ins Del : Finset Fact) : Prop :=
  (∀ f ∈ Ins, WellTyped Sig f) ∧ Disjoint Ins I ∧ Del ⊆ I

/-- The updated instance `I^U = (I ∪ Ins) \ Del`. -/
def applyUpdate (I Ins Del : Finset Fact) : Finset Fact := (I ∪ Ins) \ Del

/-- `U = (Ins, Del)` is a repair with respect to `⟨Q, I, a⟩`: `a ∈ Q(I^U)`. -/
def IsRepair (Sig : Param) (Q : Query) (I : Finset Fact) (a : List ℕ)
    (Ins Del : Finset Fact) : Prop :=
  IsUpdate Sig I Ins Del ∧ InAnswer Q (applyUpdate I Ins Del) a

/-- Yes-instances of `MA^PJ_bound` over the schema `Σ`: the input is well formed
(`Q ∈ PJ` over `Σ`, `I` is an instance over `Σ`, `len(a) = arity(Q)`) and there
is a repair `U` with respect to `⟨Q, I, a⟩` with `|U| = |Ins ∪ Del| ≤ k`. -/
def IsYes (Sig : Param) (x : Instance) : Prop :=
  IsPJ Sig x.query ∧ IsDatabase Sig x.db ∧ x.tuple.length = x.query.head.length ∧
  ∃ Ins Del : Finset Fact,
    IsRepair Sig x.query x.db.toFinset x.tuple Ins Del ∧ (Ins ∪ Del).card ≤ x.bound

end Problem
