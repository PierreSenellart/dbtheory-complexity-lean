import Mathlib

/-!
# ⪯^cod-Generalization-Verification, restricted to positive examples only

Source: ten Cate, Kolaitis, Lutz, *Query Repairs* (ICDT 2025 / LMCS full version),
Section 2 (preliminaries), Section 3 (⪯-generalizations and the verification
problem), Definition 4.1 (containment of difference ⪯^cod), and
Corollary 4.7(2), first sentence, for inputs whose examples are all positive.

Relation symbols, variables and database values are all natural numbers.
-/

namespace Problem

/-- A relational atom `R(t₁, …, tₙ)`: a relation symbol `rel` applied to a list of
arguments. In a CQ the arguments are variables; in a database instance they are
values (then the atom is a *fact*). -/
structure Atom where
  rel : ℕ
  args : List ℕ

/-- A fact `R(a₁, …, aₙ)` of a database instance (values are natural numbers). -/
abbrev Fact := Atom

/-- A conjunctive query `q(x₁, …, x_k) :− α₁, …, αₙ` without constants.
`head` is the tuple of answer variables (repetitions allowed), `body` the list of atoms.
Its arity is `head.length`. -/
structure CQ where
  head : List ℕ
  body : List Atom

/-- A data example `(I, a)`: a database instance `I` (a finite set of facts) together
with a tuple `a` of values. -/
structure DataExample where
  facts : Finset Fact
  tuple : List ℕ

/-- Safety condition: each answer variable occurs in at least one atom of the body. -/
def CQ.Safe (q : CQ) : Prop :=
  ∀ x ∈ q.head, ∃ α ∈ q.body, x ∈ α.args

/-- `a ∈ q(I)`: there is an assignment of values to the variables of `q` sending the
answer-variable tuple to `a` and every atom of the body to a fact of `I`. -/
def CQ.Answers (q : CQ) (I : Finset Fact) (a : List ℕ) : Prop :=
  ∃ h : ℕ → ℕ, q.head.map h = a ∧ ∀ α ∈ q.body, (⟨α.rel, α.args.map h⟩ : Fact) ∈ I

/-- `[[q]]`: the set of all data examples `(I, a)` with `a ∈ q(I)`. -/
def denot (q : CQ) : Set DataExample :=
  {e | q.Answers e.facts e.tuple}

/-- Query containment `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for every database instance `I`. -/
def Contained (q₁ q₂ : CQ) : Prop :=
  ∀ (I : Finset Fact) (a : List ℕ), q₁.Answers I a → q₂.Answers I a

/-- Definition 4.1 (containment of difference): `q₁ ⪯^cod_q q₂` iff
`[[q]] ⊕ [[q₁]] ⊆ [[q]] ⊕ [[q₂]]`, with `⊕` the symmetric difference. -/
def CodLE (q q₁ q₂ : CQ) : Prop :=
  symmDiff (denot q) (denot q₁) ⊆ symmDiff (denot q) (denot q₂)

/-- The strict part: `q₁ ≺^cod_q q₂` iff `q₁ ⪯^cod_q q₂` and not `q₂ ⪯^cod_q q₁`. -/
def CodLT (q q₁ q₂ : CQ) : Prop :=
  CodLE q q₁ q₂ ∧ ¬ CodLE q q₂ q₁

/-- A query fits a collection `(E⁺, ∅)` of positive examples: `a ∈ q(I)` for every
`(I, a) ∈ E⁺`. -/
def FitsPos (q : CQ) (Epos : List DataExample) : Prop :=
  ∀ e ∈ Epos, q.Answers e.facts e.tuple

/-- An instance of the problem: an annotated CQ `(q, E)` whose collection of labeled
examples `E = (E⁺, ∅)` consists of positive examples only, together with a candidate
CQ `q'`. -/
structure Instance where
  /-- the input CQ `q` -/
  q : CQ
  /-- the positive examples `E⁺` -/
  pos : List DataExample
  /-- the candidate CQ `q'` -/
  cand : CQ

/-- The atoms and facts occurring in the annotated CQ `(q, E)`. -/
def InAnnotated (q : CQ) (Epos : List DataExample) (α : Atom) : Prop :=
  α ∈ q.body ∨ ∃ e ∈ Epos, α ∈ e.facts

/-- The schema of `(q, E)`: the pair `(R, n)` belongs to it iff the relation symbol `R`
occurs with arity `n` in `q` or in an example of `E` (Remark 3.1). -/
def InSchema (q : CQ) (Epos : List DataExample) (R n : ℕ) : Prop :=
  ∃ α, InAnnotated q Epos α ∧ α.rel = R ∧ α.args.length = n

/-- The query language `L` for the annotated CQ `(q, E)`: safe CQs of the arity of `q`
that use only relation symbols of the schema of `(q, E)`, with their arities. -/
def InLanguage (q : CQ) (Epos : List DataExample) (p : CQ) : Prop :=
  p.Safe ∧ p.head.length = q.head.length ∧
    ∀ α ∈ p.body, InSchema q Epos α.rel α.args.length

/-- Condition (i) of a ⪯-generalization: `p` fits `E` and `q ⊆ p`. -/
def GenCond (q : CQ) (Epos : List DataExample) (p : CQ) : Prop :=
  FitsPos p Epos ∧ Contained q p

/-- `q'` is a ⪯^cod-generalization for `(q, (E⁺, ∅))` (Section 3): `q' ∈ L`, `q'` fits `E`,
`q ⊆ q'`, and there is no `q'' ∈ L` that fits `E` with `q ⊆ q''` and `q'' ≺^cod_q q'`. -/
def IsCodGeneralization (q : CQ) (Epos : List DataExample) (q' : CQ) : Prop :=
  InLanguage q Epos q' ∧ GenCond q Epos q' ∧
    ¬ ∃ q'' : CQ, InLanguage q Epos q'' ∧ GenCond q Epos q'' ∧ CodLT q q'' q'

/-- Well-formedness of an input: `q` and `q'` are (safe) CQs, `q'` and every example have
the arity of `q`, and every relation symbol is used with a single arity throughout the
input `(q, E, q')`. -/
def WellFormed (x : Instance) : Prop :=
  x.q.Safe ∧ x.cand.Safe ∧ x.cand.head.length = x.q.head.length ∧
    (∀ e ∈ x.pos, e.tuple.length = x.q.head.length) ∧
    ∀ α β : Atom, (InAnnotated x.q x.pos α ∨ α ∈ x.cand.body) →
      (InAnnotated x.q x.pos β ∨ β ∈ x.cand.body) →
      α.rel = β.rel → α.args.length = β.args.length

/-- Yes-instances: well-formed inputs `((q, E), q')` such that `q'` is a
⪯^cod-generalization for `(q, E)`. -/
def IsYes (x : Instance) : Prop :=
  WellFormed x ∧ IsCodGeneralization x.q x.pos x.cand

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def numSize (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of an atom or fact: its relation symbol and arguments in binary, plus one. -/
def atomSize (α : Atom) : ℕ :=
  1 + numSize α.rel + (α.args.map numSize).sum

/-- Size of a CQ: its answer variables and body atoms, plus one. -/
def cqSize (q : CQ) : ℕ :=
  1 + (q.head.map numSize).sum + (q.body.map atomSize).sum

/-- Size of a data example: its facts and its tuple of values, plus one. -/
def exampleSize (e : DataExample) : ℕ :=
  1 + e.facts.sum atomSize + (e.tuple.map numSize).sum

/-- Size of an instance: sizes of `q`, of all examples, and of `q'`. -/
def size (x : Instance) : ℕ :=
  cqSize x.q + (x.pos.map exampleSize).sum + cqSize x.cand

end Problem
