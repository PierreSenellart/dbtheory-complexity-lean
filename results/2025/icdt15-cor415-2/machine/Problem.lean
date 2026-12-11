import Mathlib

/-!
# ⪯^cod-specialization-verification with a bounded number of input examples

Formalization of the decision problems of Corollary 4.15, item 2, of
ten Cate, Kolaitis, Lutz, "Query Repairs" (ICDT 2025): given an annotated CQ
`(q, E)` and a CQ `q'`, decide whether `q'` is a ⪯^cod-specialization for `(q, E)`.
The fixed part of the input is a bound `N` on the number of input examples.

Relation names, variables and values are natural numbers.
-/

namespace Problem

/-! ## Syntax -/

/-- A relational atom `R(x₁, …, xₙ)` of a CQ (arguments are variables), or a fact
`R(a₁, …, aₙ)` of a database instance (arguments are values). The relation symbol is
given by its name `rel`; its arity is the length of `args`. -/
structure Atom where
  rel : ℕ
  args : List ℕ
deriving DecidableEq

/-- A conjunctive query `q(x₁, …, x_k) :- α₁, …, αₙ`, without constants: the tuple
`answer = [x₁, …, x_k]` of answer variables (repetitions allowed) and the body atoms
`body = [α₁, …, αₙ]`. Its arity is `answer.length`. -/
structure CQ where
  answer : List ℕ
  body : List Atom

/-- A data example `(I, a)`: a database instance `I`, given as the list of its facts,
together with a tuple `a` of values. -/
structure DataExample where
  facts : List Atom
  tuple : List ℕ

/-- A schema: a set of relation symbols, each given as a pair (name, arity). -/
abbrev Schema := Set (ℕ × ℕ)

/-- The relation symbol (name, arity) of an atom or fact. -/
def Atom.symbol (a : Atom) : ℕ × ℕ := (a.rel, a.args.length)

/-- Safety condition: every answer variable occurs in at least one body atom. -/
def CQ.IsSafe (q : CQ) : Prop :=
  ∀ x ∈ q.answer, ∃ α ∈ q.body, x ∈ α.args

/-- The CQ uses only relation symbols of the schema `S`. -/
def CQ.Over (S : Schema) (q : CQ) : Prop :=
  ∀ α ∈ q.body, α.symbol ∈ S

/-- The data example is over the schema `S`: its instance only has facts over `S`. -/
def DataExample.Over (S : Schema) (e : DataExample) : Prop :=
  ∀ f ∈ e.facts, f.symbol ∈ S

/-- The CQs of arity `k` over the schema `S` (the query language `L`). -/
def CQ.InL (S : Schema) (k : ℕ) (q : CQ) : Prop :=
  q.IsSafe ∧ q.answer.length = k ∧ q.Over S

/-! ## Semantics -/

/-- `e ∈ [[q]]`, i.e. `a ∈ q(I)` for `e = (I, a)`: there is an assignment `h` of values
to the variables of `q` that maps every body atom to a fact of `I` and the answer
tuple of `q` to `a`. -/
def CQ.Holds (q : CQ) (e : DataExample) : Prop :=
  ∃ h : ℕ → ℕ, (∀ α ∈ q.body, (⟨α.rel, α.args.map h⟩ : Atom) ∈ e.facts) ∧
    q.answer.map h = e.tuple

/-- Query containment `q₁ ⊆ q₂` for `k`-ary queries over `S`: `q₁(I) ⊆ q₂(I)` for every
database instance `I` over `S`. -/
def Contained (S : Schema) (k : ℕ) (q₁ q₂ : CQ) : Prop :=
  ∀ e : DataExample, e.Over S → e.tuple.length = k → q₁.Holds e → q₂.Holds e

/-- The containment-of-difference pre-order (Definition 4.1): `q₁ ⪯^cod_q q₂` iff
`[[q]] ⊕ [[q₁]] ⊆ [[q]] ⊕ [[q₂]]`, where `⊕` is symmetric difference, the data examples
ranging over the `k`-ary data examples over `S`. -/
def CodLe (S : Schema) (k : ℕ) (q q₁ q₂ : CQ) : Prop :=
  ∀ e : DataExample, e.Over S → e.tuple.length = k →
    Xor (q.Holds e) (q₁.Holds e) → Xor (q.Holds e) (q₂.Holds e)

/-- Strict part: `q₁ ≺^cod_q q₂` iff `q₁ ⪯^cod_q q₂` and not `q₂ ⪯^cod_q q₁`. -/
def CodLt (S : Schema) (k : ℕ) (q q₁ q₂ : CQ) : Prop :=
  CodLe S k q q₁ q₂ ∧ ¬ CodLe S k q q₂ q₁

/-- A query fits the collection of labeled examples `E = (E⁺, E⁻)`. -/
def Fits (pos neg : List DataExample) (q : CQ) : Prop :=
  (∀ e ∈ pos, q.Holds e) ∧ ∀ e ∈ neg, ¬ q.Holds e

/-- `q'` is a ⪯^cod-specialization for `(q, E)` (Section 3, with the proximity pre-order
⪯^cod), where the query language `L` is the class of `k`-ary CQs over `S`:
(i) `q' ∈ L`, `q'` fits `E` and `q' ⊆ q`, and (ii) there is no `q'' ∈ L` satisfying (i)
with `q'' ≺^cod_q q'`. -/
def IsCodSpecialization (S : Schema) (k : ℕ) (q : CQ) (pos neg : List DataExample)
    (q' : CQ) : Prop :=
  (q'.InL S k ∧ Fits pos neg q' ∧ Contained S k q' q) ∧
    ¬ ∃ q'' : CQ, (q''.InL S k ∧ Fits pos neg q'' ∧ Contained S k q'' q) ∧
      CodLt S k q q'' q'

/-! ## The decision problems -/

/-- The fixed part of the input: the bound `N` on the number of input examples
(positive plus negative). -/
def Param : Type := ℕ

/-- An input of ⪯^cod-specialization-verification: the annotated CQ `(q, E)` with
`E = (E⁺, E⁻)`, and the candidate CQ `q'`. -/
structure Instance where
  query : CQ
  pos : List DataExample
  neg : List DataExample
  candidate : CQ

/-- The relevant schema (Remark 3.1): the relation symbols occurring in `(q, E)`. -/
def Instance.schema (x : Instance) : Schema :=
  {s | (∃ α ∈ x.query.body, α.symbol = s) ∨
       (∃ e ∈ x.pos ++ x.neg, ∃ f ∈ e.facts, f.symbol = s)}

/-- Well-formedness of an input: each relation name of `(q, E)` is used with a single
arity, the CQs `q` and `q'` satisfy the safety condition, and the examples and `q'`
have the same arity as `q`. -/
def Instance.WellFormed (x : Instance) : Prop :=
  (∀ s ∈ x.schema, ∀ t ∈ x.schema, s.1 = t.1 → s.2 = t.2) ∧
  x.query.IsSafe ∧ x.candidate.IsSafe ∧
  x.candidate.answer.length = x.query.answer.length ∧
  ∀ e ∈ x.pos ++ x.neg, e.tuple.length = x.query.answer.length

/-- Binary length of a natural number (at least one bit). -/
def numSize (n : ℕ) : ℕ := max 1 n.size

/-- Size of an atom or fact: its relation name and arguments, in binary. -/
def atomSize (a : Atom) : ℕ := 1 + numSize a.rel + (a.args.map numSize).sum

/-- Size of a CQ: its answer variables and body atoms. -/
def cqSize (q : CQ) : ℕ := 1 + (q.answer.map numSize).sum + (q.body.map atomSize).sum

/-- Size of a data example: its facts and its tuple. -/
def exampleSize (e : DataExample) : ℕ :=
  1 + (e.facts.map atomSize).sum + (e.tuple.map numSize).sum

/-- Size of an input. -/
def size (x : Instance) : ℕ :=
  cqSize x.query + (x.pos.map exampleSize).sum + (x.neg.map exampleSize).sum +
    cqSize x.candidate

/-- Yes-instances for the bound `N`: the input is well-formed, has at most `N`
examples, and `q'` is a ⪯^cod-specialization for `(q, E)`. -/
def IsYes (N : Param) (x : Instance) : Prop :=
  x.WellFormed ∧ x.pos.length + x.neg.length ≤ (N : ℕ) ∧
    IsCodSpecialization x.schema x.query.answer.length x.query x.pos x.neg x.candidate

end Problem
