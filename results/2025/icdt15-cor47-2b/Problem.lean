import Mathlib

/-!
# ⪯^cod-generalization-verification with a bounded number of input examples

Formalization of the decision problems of Corollary 4.7(2), second sentence, of
"Query Repairs" (ten Cate, Kolaitis, Lutz): ⪯^cod-generalization-verification restricted
to inputs with at most `b` labeled examples, one problem for each bound `b`.

Encoding conventions (see `Problem.NOTES.md`):
* values and variables are natural numbers;
* a relation symbol is a pair `(name, arity)`; a fact or atom `(name, args)` uses the
  relation symbol `(name, args.length)`.
-/

namespace Problem

/-! ## Databases, data examples, conjunctive queries -/

/-- A fact `R(a₁,…,aₙ)`: a relation name together with the list of its argument values.
Its relation symbol is `(name, n)`. -/
abbrev Fact : Type := ℕ × List ℕ

/-- The relation symbol (name and arity) of a fact or atom. -/
def relSym (f : ℕ × List ℕ) : ℕ × ℕ := (f.1, f.2.length)

/-- A database instance: a finite set of facts. -/
abbrev DB : Type := Finset Fact

/-- The active domain `adom(I)`: all values occurring in some fact of `I`. -/
def adom (I : DB) : Set ℕ := {a | ∃ f ∈ I, a ∈ f.2}

/-- A data example `(I, a)`: a database instance together with a tuple of values. -/
abbrev DataExample : Type := DB × List ℕ

/-- A relational atom `R(x₁,…,xₙ)` of a CQ: a relation name and a list of variables
(no constants). -/
abbrev Atom : Type := ℕ × List ℕ

/-- A conjunctive query `q(x₁,…,x_k) :− α₁,…,αₙ`: the list `head` of answer variables
(repetitions allowed) and the list `body` of atoms. -/
structure CQ where
  head : List ℕ
  body : List Atom
  deriving DecidableEq

/-- The arity of a CQ. -/
def CQ.arity (q : CQ) : ℕ := q.head.length

/-- Safety condition: every answer variable occurs in at least one atom of the body. -/
def CQ.Safe (q : CQ) : Prop := ∀ x ∈ q.head, ∃ α ∈ q.body, x ∈ α.2

/-- Relation symbols used in the body of a CQ. -/
def CQ.symbols (q : CQ) : Set (ℕ × ℕ) := {s | ∃ α ∈ q.body, relSym α = s}

/-- Query output `q(I)`: the tuples `h(x₁,…,x_k)` for the assignments `h` of values to
variables that send every atom of the body to a fact of `I`. -/
def CQ.eval (q : CQ) (I : DB) : Set (List ℕ) :=
  {a | ∃ h : ℕ → ℕ, (∀ α ∈ q.body, (α.1, α.2.map h) ∈ I) ∧ q.head.map h = a}

/-- `[[q]]`: the set of all data examples `(I, a)` with `a ∈ q(I)`. -/
def CQ.den (q : CQ) : Set DataExample := {e | e.2 ∈ q.eval e.1}

/-- Query containment `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for every database instance `I`. -/
def Contained (q₁ q₂ : CQ) : Prop := ∀ I : DB, q₁.eval I ⊆ q₂.eval I

/-! ## Labeled examples and fitting -/

/-- A collection of labeled examples `E = (E⁺, E⁻)`. -/
structure Examples where
  pos : Finset DataExample
  neg : Finset DataExample
  deriving DecidableEq

/-- `q` fits `E`: `a ∈ q(I)` for each `(I, a) ∈ E⁺` and `a ∉ q(I)` for each `(I, a) ∈ E⁻`. -/
def Fits (q : CQ) (E : Examples) : Prop :=
  (∀ e ∈ E.pos, e.2 ∈ q.eval e.1) ∧ (∀ e ∈ E.neg, e.2 ∉ q.eval e.1)

/-- Relation symbols occurring in a collection of labeled examples. -/
def Examples.symbols (E : Examples) : Set (ℕ × ℕ) :=
  {s | ∃ e ∈ E.pos ∪ E.neg, ∃ f ∈ e.1, relSym f = s}

/-! ## Containment-of-difference proximity pre-order and generalizations -/

/-- Definition 4.1: `q₁ ⪯^cod_q q₂` iff `[[q]] ⊕ [[q₁]] ⊆ [[q]] ⊕ [[q₂]]`. -/
def CodLE (q q₁ q₂ : CQ) : Prop := symmDiff q.den q₁.den ⊆ symmDiff q.den q₂.den

/-- Strict part: `q₁ ≺^cod_q q₂` iff `q₁ ⪯^cod_q q₂` and not `q₂ ⪯^cod_q q₁`. -/
def CodLT (q q₁ q₂ : CQ) : Prop := CodLE q q₁ q₂ ∧ ¬ CodLE q q₂ q₁

/-- The candidate queries for an annotated CQ `(q, E)`: safe CQs of the arity of `q` that
use only relation symbols occurring in `(q, E)` (Remark 3.1). -/
def Candidate (q : CQ) (E : Examples) (q' : CQ) : Prop :=
  q'.Safe ∧ q'.arity = q.arity ∧ q'.symbols ⊆ q.symbols ∪ E.symbols

/-- Condition (i) of a ⪯-generalization: `q'` fits `E` and `q ⊆ q'`. -/
def GenCond (q : CQ) (E : Examples) (q' : CQ) : Prop :=
  Fits q' E ∧ Contained q q'

/-- `q'` is a ⪯^cod-generalization for `(q, E)` (Section 3 with Definition 4.1):
(i) `q'` fits `E` and `q ⊆ q'`, and (ii) there is no CQ `q''` with `q'' ≺^cod_q q'`
satisfying (i). -/
def IsCodGeneralization (q : CQ) (E : Examples) (q' : CQ) : Prop :=
  Candidate q E q' ∧ GenCond q E q' ∧
    ¬ ∃ q'' : CQ, Candidate q E q'' ∧ GenCond q E q'' ∧ CodLT q q'' q'

/-! ## The decision problems -/

/-- The fixed part: the bound `b` on the number of input examples. -/
abbrev Param : Type := ℕ

/-- An input of ⪯^cod-generalization-verification: an annotated CQ `(q, E)` and a CQ `q'`. -/
structure Instance where
  q : CQ
  E : Examples
  q' : CQ
  deriving DecidableEq

/-- Well-formedness of an input: `q` and `q'` are (safe) CQs of the same arity `k`, every
example is a data example with a `k`-tuple of values from the active domain of its
database instance. -/
def WellFormed (x : Instance) : Prop :=
  x.q.Safe ∧ x.q'.Safe ∧ x.q'.arity = x.q.arity ∧
    ∀ e ∈ x.E.pos ∪ x.E.neg, e.2.length = x.q.arity ∧ ∀ a ∈ e.2, a ∈ adom e.1

/-- The number of input examples `|E⁺| + |E⁻|`. -/
def Instance.numExamples (x : Instance) : ℕ := x.E.pos.card + x.E.neg.card

/-- Yes-instances for bound `b`: well-formed inputs with at most `b` examples such that
`q'` is a ⪯^cod-generalization for `(q, E)`. -/
def IsYes (b : Param) (x : Instance) : Prop :=
  WellFormed x ∧ x.numExamples ≤ b ∧ IsCodGeneralization x.q x.E x.q'

/-! ## Size -/

/-- Length of the binary representation of a natural number (`0` has length `1`). -/
def bits (n : ℕ) : ℕ := max (Nat.size n) 1

/-- Size of a list of numbers: one unit per entry plus its binary length. -/
def listSize (l : List ℕ) : ℕ := (l.map fun n => bits n + 1).sum

/-- Size of a fact or atom: its relation name and its arguments. -/
def factSize (f : ℕ × List ℕ) : ℕ := 1 + bits f.1 + listSize f.2

/-- Size of a data example: its facts and its tuple. -/
def exampleSize (e : DataExample) : ℕ := 1 + (∑ f ∈ e.1, factSize f) + listSize e.2

/-- Size of a CQ: its answer variables and its atoms. -/
def cqSize (q : CQ) : ℕ := 1 + listSize q.head + (q.body.map factSize).sum

/-- Size of an input: total size of `q`, of all labeled examples, and of `q'`. -/
def size (x : Instance) : ℕ :=
  cqSize x.q + (∑ e ∈ x.E.pos, exampleSize e) + (∑ e ∈ x.E.neg, exampleSize e) + cqSize x.q'

end Problem
