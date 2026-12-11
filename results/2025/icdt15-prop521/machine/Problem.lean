import Mathlib

/-!
# Testing `sdi-dist(q, q') ≤ 1/k` for conjunctive queries

Decision problem of Proposition 5.21 of "Query Repairs" (ten Cate, Kolaitis, Lutz,
ICDT 2025): on input CQs `q`, `q'` and a natural number `k ≥ 0` given in unary,
decide whether `sdi-dist(q, q') ≤ 1/k`.

Relation symbols, variables and database values are all encoded as natural numbers.
-/

namespace Problem

/-- A relational atom `R(x₁, …, xₙ)`: a relation symbol and a list of variables
(CQs use no constants). -/
structure Atom where
  rel : ℕ
  args : List ℕ

/-- A `k`-ary conjunctive query `q(x₁, …, x_k) :- α₁, …, αₙ`: the sequence of answer
variables (repetitions allowed) and the list of body atoms. -/
structure CQ where
  head : List ℕ
  body : List Atom

/-- The arity of a CQ: the length of its sequence of answer variables. -/
def CQ.arity (q : CQ) : ℕ := q.head.length

/-- The size `|q|` of a CQ: its number of atoms. -/
def CQ.numAtoms (q : CQ) : ℕ := q.body.length

/-- Safety condition: every answer variable occurs in at least one atom. -/
def CQ.Safe (q : CQ) : Prop :=
  ∀ x ∈ q.head, ∃ α ∈ q.body, x ∈ α.args

/-- A fact `R(a₁, …, aₙ)` of a database instance: a relation symbol and a tuple of
values. -/
abbrev Fact := ℕ × List ℕ

/-- A database instance: a finite set of facts. Its size is its number of facts
(`Finset.card`). -/
abbrev DB := Finset Fact

/-- The query output `q(I)`: the set of tuples `h(x₁, …, x_k)` for the assignments `h`
of values to variables that send every atom of `q` to a fact of `I`. -/
def CQ.eval (q : CQ) (I : DB) : Set (List ℕ) :=
  {a | ∃ h : ℕ → ℕ, (∀ α ∈ q.body, (α.rel, α.args.map h) ∈ I) ∧ q.head.map h = a}

/-- The atoms of the two input queries. -/
def atomsOf (q q' : CQ) : List Atom := q.body ++ q'.body

/-- The schema `S` of the two queries is the set of relation symbols occurring in them,
each with the arity with which it is used. A fact is over `S` if its relation symbol
occurs in one of the queries with the same number of arguments as the fact. -/
def FactOverSchema (q q' : CQ) (f : Fact) : Prop :=
  ∃ α ∈ atomsOf q q', α.rel = f.1 ∧ α.args.length = f.2.length

/-- A database instance over the schema of `q` and `q'`. -/
def DBOverSchema (q q' : CQ) (I : DB) : Prop :=
  ∀ f ∈ I, FactOverSchema q q' f

/-- Each relation symbol is used with a single arity throughout `q` and `q'`. -/
def ConsistentArities (q q' : CQ) : Prop :=
  ∀ α ∈ atomsOf q q', ∀ β ∈ atomsOf q q', α.rel = β.rel → α.args.length = β.args.length

/-- The input is a well-formed pair of CQs over a common schema, of the same arity,
both satisfying the safety condition. -/
def WellFormed (q q' : CQ) : Prop :=
  ConsistentArities q q' ∧ q.Safe ∧ q'.Safe ∧ q.arity = q'.arity

/-- `I` distinguishes `q` and `q'`: it is an instance over their schema with
`q(I) ≠ q'(I)`. -/
def Distinguishes (q q' : CQ) (I : DB) : Prop :=
  DBOverSchema q q' I ∧ q.eval I ≠ q'.eval I

/-- `sdi-dist(q, q') = 1/n`, where `n` is the number of facts of a smallest instance `I`
with `q(I) ≠ q'(I)`, or `0` if no such instance exists (Definition 5.17).
The value lies in `ℝ≥0∞`, where `1/0 = ∞`. -/
noncomputable def sdiDist (q q' : CQ) : ENNReal :=
  open Classical in
  if h : ∃ n : ℕ, ∃ I : DB, I.card = n ∧ Distinguishes q q' I then
    ((Nat.find h : ℕ) : ENNReal)⁻¹
  else 0

/-- An instance of the problem: two CQs `q`, `q'` and a natural number `k`. -/
structure Instance where
  q : CQ
  q' : CQ
  k : ℕ

/-- Length of the binary representation of a natural number (at least one digit). -/
def binLen (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Encoding size of a list of numbers: one separator per element plus the binary
lengths of the elements. -/
def listSize (l : List ℕ) : ℕ := (l.map fun n => binLen n + 1).sum + 1

/-- Encoding size of an atom. -/
def Atom.size (α : Atom) : ℕ := binLen α.rel + listSize α.args + 1

/-- Encoding size of a CQ: its answer variables and all of its atoms. -/
def CQ.size (q : CQ) : ℕ := listSize q.head + (q.body.map Atom.size).sum + 1

/-- Size of an instance: the encodings of the two queries, plus `k` in unary. -/
def size (x : Instance) : ℕ := x.q.size + x.q'.size + x.k + 1

/-- Yes-instances: `q`, `q'` are well-formed CQs of the same arity over a common schema,
and `sdi-dist(q, q') ≤ 1/k` (in `ℝ≥0∞`, so `1/0 = ∞`). -/
def IsYes (x : Instance) : Prop :=
  WellFormed x.q x.q' ∧ sdiDist x.q x.q' ≤ ((x.k : ℕ) : ENNReal)⁻¹

end Problem
