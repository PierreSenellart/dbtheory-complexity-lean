import Mathlib

/-!
# `⪯^cod`-generalization-existence

Input: an annotated CQ `(q, E)`, i.e. a conjunctive query `q` together with a
collection `E = (E⁺, E⁻)` of labeled data examples of the same arity as `q`.
Yes-instances: those for which a `⪯^cod`-generalization for `(q, E)` exists
(Section 3 and Definition 4.1 of the paper).

Relation symbols, query variables and database values are natural numbers.
The schema is the set of relation symbols occurring in `(q, E)` (Remark 3.1),
each with the arity with which it is used there.
-/

namespace Problem

/-- An atom / fact `R(a₁, …, aₙ)`: a relation symbol together with its argument list. -/
abbrev Atom := ℕ × List ℕ

/-- A conjunctive query `q(x₁, …, x_k) :- α₁, …, αₙ`: the list of answer variables
`x₁, …, x_k` (repetitions allowed) and the list of body atoms, whose arguments are
variables (CQs use no constants). Its arity is `head.length`. -/
structure CQ where
  head : List ℕ
  body : List Atom
  deriving DecidableEq

/-- A data example `(I, a)`: a database instance `I`, a finite set of facts given as a
list, together with a tuple `a` of values. -/
structure DataExample where
  facts : List Atom
  tuple : List ℕ
  deriving DecidableEq

/-- An input: an annotated CQ `(q, E)` with `E = (E⁺, E⁻)`. -/
structure Instance where
  query : CQ
  pos : List DataExample
  neg : List DataExample
  deriving DecidableEq

/-! ### Size -/

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def numSize (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of a list of numbers: the binary lengths of its entries plus one per entry. -/
def listSize (l : List ℕ) : ℕ := (l.map fun n => numSize n + 1).sum + 1

/-- Size of an atom / fact. -/
def atomSize (a : Atom) : ℕ := numSize a.1 + listSize a.2 + 1

/-- Size of a list of atoms / facts. -/
def atomsSize (l : List Atom) : ℕ := (l.map atomSize).sum + 1

/-- Size of a CQ. -/
def cqSize (q : CQ) : ℕ := listSize q.head + atomsSize q.body

/-- Size of a data example. -/
def exampleSize (e : DataExample) : ℕ := atomsSize e.facts + listSize e.tuple

/-- Size of an input: total length of the encoding of the query and of all examples,
every number being written in binary. -/
def size (x : Instance) : ℕ :=
  cqSize x.query + ((x.pos.map exampleSize).sum + 1) + ((x.neg.map exampleSize).sum + 1)

/-! ### Semantics of CQs -/

/-- `(I, a) ∈ [[q]]`, i.e. `a ∈ q(I)`: some assignment of values to the variables of `q`
sends every body atom to a fact of `I` and the answer variables to `a`. -/
def Answers (q : CQ) (e : DataExample) : Prop :=
  ∃ h : ℕ → ℕ, (∀ α ∈ q.body, (α.1, α.2.map h) ∈ e.facts) ∧ q.head.map h = e.tuple

/-- `q` fits the collection of labeled examples `E = (E⁺, E⁻)`. -/
def Fits (q : CQ) (pos neg : List DataExample) : Prop :=
  (∀ e ∈ pos, Answers q e) ∧ (∀ e ∈ neg, ¬ Answers q e)

/-! ### The schema of an input -/

/-- All atoms and facts occurring in the annotated CQ `(q, E)`. -/
def Instance.allAtoms (x : Instance) : List Atom :=
  x.query.body ++ (x.pos.flatMap DataExample.facts) ++ (x.neg.flatMap DataExample.facts)

/-- Every relation symbol is used with a single arity throughout `(q, E)`, so that
`(q, E)` determines a schema. -/
def Instance.ConsistentArities (x : Instance) : Prop :=
  ∀ α ∈ x.allAtoms, ∀ β ∈ x.allAtoms, α.1 = β.1 → α.2.length = β.2.length

/-- An atom is over the schema of `(q, E)`: its relation symbol occurs in `(q, E)`,
with the same number of arguments. -/
def Instance.AtomOverSchema (x : Instance) (α : Atom) : Prop :=
  ∃ β ∈ x.allAtoms, β.1 = α.1 ∧ β.2.length = α.2.length

/-- A data example whose database instance is over the schema of `(q, E)`. -/
def Instance.ExampleOverSchema (x : Instance) (e : DataExample) : Prop :=
  ∀ α ∈ e.facts, x.AtomOverSchema α

/-- A CQ is safe: every answer variable occurs in some body atom. -/
def CQ.Safe (q : CQ) : Prop :=
  ∀ v ∈ q.head, ∃ α ∈ q.body, v ∈ α.2

/-- The CQs considered as candidates for `(q, E)`: CQs over the schema of `(q, E)`
(i.e. using only relation symbols occurring in `(q, E)`, Remark 3.1), safe, and of the
same arity as `q`. -/
def Instance.IsCandidate (x : Instance) (q' : CQ) : Prop :=
  q'.head.length = x.query.head.length ∧ q'.Safe ∧ ∀ α ∈ q'.body, x.AtomOverSchema α

/-- `[[q']]`, restricted to data examples over the schema of `(q, E)`. -/
def Instance.denot (x : Instance) (q' : CQ) : Set DataExample :=
  {e | x.ExampleOverSchema e ∧ Answers q' e}

/-- Query containment `q₁ ⊆ q₂` (over all database instances over the schema). -/
def Instance.Contained (x : Instance) (q₁ q₂ : CQ) : Prop :=
  x.denot q₁ ⊆ x.denot q₂

/-- Definition 4.1: `q₁ ⪯^cod_q q₂` iff `[[q]] ⊕ [[q₁]] ⊆ [[q]] ⊕ [[q₂]]`, where `q` is the
query of the input and `⊕` is symmetric difference. -/
def Instance.CodLe (x : Instance) (q₁ q₂ : CQ) : Prop :=
  symmDiff (x.denot x.query) (x.denot q₁) ⊆ symmDiff (x.denot x.query) (x.denot q₂)

/-- Strict part `q₁ ≺^cod_q q₂`. -/
def Instance.CodLt (x : Instance) (q₁ q₂ : CQ) : Prop :=
  x.CodLe q₁ q₂ ∧ ¬ x.CodLe q₂ q₁

/-- Condition (i) of a generalization: `q'` is a candidate CQ, fits `E`, and `q ⊆ q'`. -/
def Instance.GenCond (x : Instance) (q' : CQ) : Prop :=
  x.IsCandidate q' ∧ Fits q' x.pos x.neg ∧ x.Contained x.query q'

/-- `q'` is a `⪯^cod`-generalization for `(q, E)`: it satisfies (i), and (ii) no CQ `q''`
satisfying (i) has `q'' ≺^cod_q q'`. -/
def Instance.IsCodGeneralization (x : Instance) (q' : CQ) : Prop :=
  x.GenCond q' ∧ ¬ ∃ q'' : CQ, x.GenCond q'' ∧ x.CodLt q'' q'

/-- Well-formedness of the input: `q` is a safe CQ, the relation symbols are used with
consistent arities, and every example has the arity of `q`. -/
def Instance.WellFormed (x : Instance) : Prop :=
  x.query.Safe ∧ x.ConsistentArities ∧
  (∀ e ∈ x.pos, e.tuple.length = x.query.head.length) ∧
  (∀ e ∈ x.neg, e.tuple.length = x.query.head.length)

/-- Yes-instances of `⪯^cod`-generalization-existence: well-formed annotated CQs `(q, E)`
for which a `⪯^cod`-generalization exists. -/
def IsYes (x : Instance) : Prop :=
  x.WellFormed ∧ ∃ q' : CQ, x.IsCodGeneralization q'

end Problem
