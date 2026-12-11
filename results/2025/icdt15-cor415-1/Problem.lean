import Mathlib

/-!
# `⪯^cod`-specialization-existence

Input: an annotated CQ `(q, E)` with `E = (E⁺, E⁻)`.
Output: yes iff there is a `⪯^cod`-specialization for `(q, E)`
(ten Cate, Kolaitis, Lutz, *Query Repairs*, ICDT 2025, Sections 2–4).
-/

namespace Problem

/-- An atom `R(t₁, …, tₙ)`: a relation symbol `R` (a natural number) and a list of
arguments. Used both for the atoms of a CQ body (arguments are variables) and for the
facts of a database instance (arguments are values). Variables and values are natural
numbers. -/
structure Atom where
  rel : ℕ
  args : List ℕ
deriving DecidableEq, Repr

/-- A conjunctive query `q(x₁, …, x_k) :- α₁, …, αₙ` (no constants). `head` is the
sequence of answer variables (repetitions allowed), `body` the list of atoms. -/
structure CQ where
  head : List ℕ
  body : List Atom
deriving DecidableEq, Repr

/-- A data example `(I, a)`: a finite database instance `I` (list of facts) and a tuple
`a` of values. -/
structure DataExample where
  facts : List Atom
  tuple : List ℕ
deriving DecidableEq, Repr

/-- An annotated CQ `(q, E)` with `E = (E⁺, E⁻)`: the input query, the positive examples
and the negative examples. -/
structure Instance where
  query : CQ
  pos : List DataExample
  neg : List DataExample
deriving DecidableEq, Repr

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def bitLen (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of an atom / fact: the relation symbol and its arguments in binary. -/
def Atom.size (α : Atom) : ℕ := 1 + bitLen α.rel + (α.args.map bitLen).sum

/-- Size of a CQ: its answer variables and its atoms. -/
def CQ.size (q : CQ) : ℕ := 1 + (q.head.map bitLen).sum + (q.body.map Atom.size).sum

/-- Size of a data example: its facts and its distinguished tuple. -/
def DataExample.size (e : DataExample) : ℕ :=
  1 + (e.facts.map Atom.size).sum + (e.tuple.map bitLen).sum

/-- Size of an annotated CQ: size of the query plus the sizes of all examples. -/
def size (x : Instance) : ℕ :=
  x.query.size + (x.pos.map DataExample.size).sum + (x.neg.map DataExample.size).sum

/-- `e ∈ [[q]]`, i.e. `a ∈ q(I)` for `e = (I, a)`: some assignment `h` of values to the
variables maps every body atom of `q` to a fact of `I` and the answer tuple of `q` to `a`. -/
def CQ.Holds (q : CQ) (e : DataExample) : Prop :=
  ∃ h : ℕ → ℕ, (∀ α ∈ q.body, (⟨α.rel, α.args.map h⟩ : Atom) ∈ e.facts) ∧
    q.head.map h = e.tuple

/-- Safety condition: every answer variable occurs in at least one body atom. -/
def CQ.Safe (q : CQ) : Prop := ∀ x ∈ q.head, ∃ α ∈ q.body, x ∈ α.args

/-- The arity `k` of the annotated CQ: the number of answer variables of the input query. -/
def Instance.arity (x : Instance) : ℕ := x.query.head.length

/-- The relation symbol `R` with arity `n` occurs in `(q, E)`: some atom of `q` or some
fact of an example of `E` uses `R` with `n` arguments. The schema `S` of the problem is
the set of relation symbols occurring in `(q, E)` (Remark 3.1). -/
def Instance.InSchema (x : Instance) (R n : ℕ) : Prop :=
  (∃ α ∈ x.query.body, α.rel = R ∧ α.args.length = n) ∨
  (∃ e ∈ x.pos ++ x.neg, ∃ f ∈ e.facts, f.rel = R ∧ f.args.length = n)

/-- Well-formedness of the input: every relation symbol is used with a single arity, the
input query is a (safe) CQ, and every example has the arity of the query. -/
def Instance.WellFormed (x : Instance) : Prop :=
  (∀ R n m, x.InSchema R n → x.InSchema R m → n = m) ∧
  x.query.Safe ∧
  (∀ e ∈ x.pos ++ x.neg, e.tuple.length = x.arity)

/-- `q` is a `k`-ary CQ over the schema `S` of `(q, E)`: right arity, safe, and every
atom uses a relation symbol of `S` with its arity. These are the candidate queries
(Remark 3.1). -/
def Instance.IsCQ (x : Instance) (q : CQ) : Prop :=
  q.head.length = x.arity ∧ q.Safe ∧ ∀ α ∈ q.body, x.InSchema α.rel α.args.length

/-- `e` is a `k`-ary data example over the schema `S`. -/
def Instance.IsExample (x : Instance) (e : DataExample) : Prop :=
  e.tuple.length = x.arity ∧ ∀ f ∈ e.facts, x.InSchema f.rel f.args.length

/-- Query containment `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for every database instance `I` over `S`. -/
def Instance.Contained (x : Instance) (q₁ q₂ : CQ) : Prop :=
  ∀ e, x.IsExample e → q₁.Holds e → q₂.Holds e

/-- `q` fits `E = (E⁺, E⁻)`: `E⁺ ⊆ [[q]]` and `E⁻ ∩ [[q]] = ∅`. -/
def Instance.Fits (x : Instance) (q : CQ) : Prop :=
  (∀ e ∈ x.pos, q.Holds e) ∧ ∀ e ∈ x.neg, ¬ q.Holds e

/-- Definition 4.1 (containment of difference): `q₁ ⪯^cod_q q₂` iff
`[[q]] ⊕ [[q₁]] ⊆ [[q]] ⊕ [[q₂]]`, `⊕` being symmetric difference. -/
def Instance.CodLe (x : Instance) (q q₁ q₂ : CQ) : Prop :=
  ∀ e, x.IsExample e → ¬ (q.Holds e ↔ q₁.Holds e) → ¬ (q.Holds e ↔ q₂.Holds e)

/-- Strict part: `q₁ ≺^cod_q q₂` iff `q₁ ⪯^cod_q q₂` and not `q₂ ⪯^cod_q q₁`. -/
def Instance.CodLt (x : Instance) (q q₁ q₂ : CQ) : Prop :=
  x.CodLe q q₁ q₂ ∧ ¬ x.CodLe q q₂ q₁

/-- Condition (i) of a specialization: `q'` is a CQ (over `S`, arity `k`) that fits `E`
and satisfies `q' ⊆ q`. -/
def Instance.SpecCandidate (x : Instance) (q' : CQ) : Prop :=
  x.IsCQ q' ∧ x.Fits q' ∧ x.Contained q' x.query

/-- `q'` is a `⪯^cod`-specialization for `(q, E)` (Section 3): `q'` satisfies (i), and
there is no CQ `q''` satisfying (i) with `q'' ≺^cod_q q'`. -/
def Instance.IsCodSpecialization (x : Instance) (q' : CQ) : Prop :=
  x.SpecCandidate q' ∧ ∀ q'', x.SpecCandidate q'' → ¬ x.CodLt x.query q'' q'

/-- Yes-instances of `⪯^cod`-specialization-existence: the input is a well-formed
annotated CQ and a `⪯^cod`-specialization for it exists. -/
def IsYes (x : Instance) : Prop :=
  x.WellFormed ∧ ∃ q', x.IsCodSpecialization q'

end Problem
