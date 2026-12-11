import Mathlib

/-!
# Safety of RA expressions with external predicates

Formalization of the decision problem of Proposition 18, item 3 (safety part) of
"Queries with External Predicates" (ICDT 2025): given an access schema `E`, a database
schema `S` and an `E`-expression of relational algebra over `S`, decide whether the
expression is safe, i.e. whether its output is finite for every `E`-interpretation and
every database over `S` (Definition 11).

Conventions:
* The countably infinite set of values `V` is `ℕ`.
* A `k`-ary tuple is a list of `k` values; positions are numbered `1, …, k` as in the paper.
* Database predicates and external predicates are two disjoint families of names,
  both indexed by natural numbers.
-/

namespace Problem

/-- Values: the countably infinite set `V` of the paper. -/
abbrev Value := ℕ

/-- A (generalized) tuple of values; a `k`-ary tuple is a list of length `k`. -/
abbrev Tuple := List Value

/-- An access pattern `I ⇝ O`, given by the pair of sets of positions `(I, O)`. -/
abbrev AccessPattern := Finset ℕ × Finset ℕ

/-- Syntax of `E`-expressions of RA over `S` (Section 3):
`E ::= R | L | α | E ∪ E | E − E | E × E | σ_{i=j}(E) | π_s(E)`. -/
inductive Expr : Type
  /-- A database predicate `R`, given by its index in the database schema. -/
  | db (R : ℕ)
  /-- An external predicate `L`, given by its index in the access schema. -/
  | ext (L : ℕ)
  /-- A constant tuple `α ∈ V*`. -/
  | const (α : Tuple)
  /-- Union `E₁ ∪ E₂`. -/
  | union (e₁ e₂ : Expr)
  /-- Difference `E₁ − E₂`. -/
  | diff (e₁ e₂ : Expr)
  /-- Cartesian product `E₁ × E₂`. -/
  | prod (e₁ e₂ : Expr)
  /-- Selection `σ_{i=j}(E)` (positions numbered from `1`). -/
  | select (i j : ℕ) (e : Expr)
  /-- Projection `π_s(E)`, `s ∈ ℕ*` a list of positions, possibly with repetitions. -/
  | proj (s : List ℕ) (e : Expr)
  deriving DecidableEq, Repr

/-- An instance: a database schema, an access schema, and an RA expression.

* `dbSchema`: the database schema `S`; database predicate number `R` (for
  `R < dbSchema.length`) belongs to `S` and has arity `dbSchema[R]`.
* `accessSchema`: the access schema `E`; external predicate number `L` (for
  `L < accessSchema.length`) belongs to `E`, has arity `(accessSchema[L]).1` and set of
  access patterns `E(L) = (accessSchema[L]).2`.
* `expr`: the RA expression. -/
structure Instance : Type where
  dbSchema : List ℕ
  accessSchema : List (ℕ × Finset AccessPattern)
  expr : Expr
  deriving DecidableEq

/-! ## Well-formedness -/

/-- Arity of an expression with respect to the schemas, or `none` if the expression is not
a well-formed `E`-expression over `S`: predicates must belong to the schemas, the arguments
of `∪` and `−` must have equal arity, and the positions used in selections and projections
must be positions of the argument (between `1` and its arity). -/
def arity (S : List ℕ) (E : List (ℕ × Finset AccessPattern)) : Expr → Option ℕ
  | .db R => S[R]?
  | .ext L => (E[L]?).map Prod.fst
  | .const α => some α.length
  | .union e₁ e₂ => do
      let a ← arity S E e₁
      let b ← arity S E e₂
      if a = b then some a else none
  | .diff e₁ e₂ => do
      let a ← arity S E e₁
      let b ← arity S E e₂
      if a = b then some a else none
  | .prod e₁ e₂ => do
      let a ← arity S E e₁
      let b ← arity S E e₂
      some (a + b)
  | .select i j e => do
      let a ← arity S E e
      if 1 ≤ i ∧ i ≤ a ∧ 1 ≤ j ∧ j ≤ a then some a else none
  | .proj s e => do
      let a ← arity S E e
      if ∀ k ∈ s, 1 ≤ k ∧ k ≤ a then some s.length else none

/-- An access pattern `I ⇝ O` is a `k`-ary access pattern: `I, O ⊆ [k] = {1, …, k}`. -/
def IsPatternOfArity (k : ℕ) (p : AccessPattern) : Prop :=
  (∀ i ∈ p.1, 1 ≤ i ∧ i ≤ k) ∧ (∀ o ∈ p.2, 1 ≤ o ∧ o ≤ k)

/-- The access schema is well formed: every external predicate of arity `k` is mapped to a
set of `k`-ary access patterns (Definition 2). -/
def AccessSchemaWF (E : List (ℕ × Finset AccessPattern)) : Prop :=
  ∀ e ∈ E, ∀ p ∈ e.2, IsPatternOfArity e.1 p

/-- The instance is a well-formed `E`-expression over `S`. -/
def WellFormed (x : Instance) : Prop :=
  AccessSchemaWF x.accessSchema ∧ (arity x.dbSchema x.accessSchema x.expr).isSome

/-! ## Access patterns and `E`-interpretations (Definitions 1, 2, 5, Remark 3) -/

/-- The restriction of a tuple `γ` to a set `P` of positions, i.e. the `P`-tuple obtained
from `γ`, encoded as the list of the values of `γ` at the positions of `P` taken in
increasing order. -/
def restrict (γ : Tuple) (P : Finset ℕ) : Tuple :=
  (P.sort (· ≤ ·)).map (fun p => γ.getD (p - 1) 0)

/-- `Access^{I⇝O}_R(α)`: the set of `O`-tuples `β` such that some tuple `γ ∈ R` extends both
the `I`-tuple `α` and `β` (Definition 1). An `I`-tuple is encoded as the list of its values
at the positions of `I` in increasing order. -/
def access (R : Set Tuple) (I O : Finset ℕ) (α : Tuple) : Set Tuple :=
  {β | ∃ γ ∈ R, restrict γ I = α ∧ restrict γ O = β}

/-- Relation `R` supports the access pattern `I ⇝ O` (Definition 1): `Access^{I⇝O}_R(α)` is
finite for every `I`-tuple `α`, and the function `Access^{I⇝O}_R` is computable, i.e. some
computable function maps (the encoding of) each `I`-tuple to a list enumerating the finite
set `Access^{I⇝O}_R(α)`. -/
def Supports (R : Set Tuple) (p : AccessPattern) : Prop :=
  (∀ α : Tuple, α.length = p.1.card → (access R p.1 p.2 α).Finite) ∧
  ∃ f : Tuple → List Tuple, Computable f ∧
    ∀ α : Tuple, α.length = p.1.card → {β | β ∈ f α} = access R p.1 p.2 α

/-- The trivial access pattern `[k] ⇝ ∅`. -/
def trivialPattern (k : ℕ) : AccessPattern := (Finset.Icc 1 k, ∅)

/-- `λ` is an `E`-interpretation (Definition 5): for each external predicate `L ∈ E` of
arity `k`, `λ(L)` is a set of `k`-ary tuples that supports every access pattern of `E(L)`,
as well as the trivial pattern `[k] ⇝ ∅` that access schemas are assumed to always contain
(Remark 3). Values of `λ` on names outside `E` are irrelevant. -/
def IsInterpretation (E : List (ℕ × Finset AccessPattern)) (lam : ℕ → Set Tuple) : Prop :=
  ∀ L (h : L < E.length),
    (∀ t ∈ lam L, t.length = E[L].1) ∧
    (∀ p ∈ E[L].2, Supports (lam L) p) ∧
    Supports (lam L) (trivialPattern E[L].1)

/-- `D` is a database over `S`: each `R ∈ S` is mapped to a finite relation of arity
`ar(R)`. Values of `D` on names outside `S` are irrelevant. -/
def IsDatabase (S : List ℕ) (D : ℕ → Set Tuple) : Prop :=
  ∀ R (h : R < S.length), (D R).Finite ∧ ∀ t ∈ D R, t.length = S[R]

/-! ## Semantics -/

/-- The semantics `⟦E⟧(λ, D)` of an RA expression (unnamed perspective). -/
def eval (lam D : ℕ → Set Tuple) : Expr → Set Tuple
  | .db R => D R
  | .ext L => lam L
  | .const α => {α}
  | .union e₁ e₂ => eval lam D e₁ ∪ eval lam D e₂
  | .diff e₁ e₂ => eval lam D e₁ \ eval lam D e₂
  | .prod e₁ e₂ => {t | ∃ t₁ ∈ eval lam D e₁, ∃ t₂ ∈ eval lam D e₂, t = t₁ ++ t₂}
  | .select i j e => {t | t ∈ eval lam D e ∧ t[i - 1]? = t[j - 1]?}
  | .proj s e => {t | ∃ u ∈ eval lam D e, t = s.map (fun k => u.getD (k - 1) 0)}

/-- The expression is safe (Definition 11): `⟦E⟧(λ, D)` is finite for every
`E`-interpretation `λ` and every database `D` over `S`. -/
def IsSafe (x : Instance) : Prop :=
  ∀ lam D : ℕ → Set Tuple, IsInterpretation x.accessSchema lam → IsDatabase x.dbSchema D →
    (eval lam D x.expr).Finite

/-- Yes-instances: well-formed `E`-expressions over `S` that are safe. -/
def IsYes (x : Instance) : Prop :=
  WellFormed x ∧ IsSafe x

/-! ## Size -/

/-- Length of the binary representation of a natural number (at least `1`). -/
def numSize (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a list of numbers: one symbol per entry plus the binary length of each entry. -/
def listSize (l : List ℕ) : ℕ := (l.map (fun n => 1 + numSize n)).sum

/-- Size of a finite set of numbers. -/
def finsetSize (s : Finset ℕ) : ℕ := s.sum (fun n => 1 + numSize n)

/-- Size of an expression: one symbol per node, plus the binary length of the numbers
(predicate names, constants, positions) it contains. -/
def exprSize : Expr → ℕ
  | .db R => 1 + numSize R
  | .ext L => 1 + numSize L
  | .const α => 1 + listSize α
  | .union e₁ e₂ => 1 + exprSize e₁ + exprSize e₂
  | .diff e₁ e₂ => 1 + exprSize e₁ + exprSize e₂
  | .prod e₁ e₂ => 1 + exprSize e₁ + exprSize e₂
  | .select i j e => 1 + numSize i + numSize j + exprSize e
  | .proj s e => 1 + listSize s + exprSize e

/-- Size of the access schema: for each external predicate, its arity and its access
patterns, each pattern contributing the sizes of its two sets of positions. -/
def accessSchemaSize (E : List (ℕ × Finset AccessPattern)) : ℕ :=
  (E.map (fun e => 1 + numSize e.1 +
    e.2.sum (fun p => 1 + finsetSize p.1 + finsetSize p.2))).sum

/-- Size of an instance: sizes of the database schema, access schema and expression. -/
def size (x : Instance) : ℕ :=
  listSize x.dbSchema + accessSchemaSize x.accessSchema + exprSize x.expr

end Problem
