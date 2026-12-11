import Mathlib

/-!
# ⪯^cod-generalization-existence with a bounded number of examples

Definitions following ten Cate, Kolaitis, Lutz, "Query Repairs"
(Sections 2, 3 and 4, Definition 4.1, Corollary 4.7(1)).

Relation symbols, variables and database values are all natural numbers.
-/

namespace Problem

/-- A fact `R(a₁, …, aₙ)` of a database instance (relation symbol, list of values).
The same representation is used for an atom `R(x₁, …, xₙ)` of a CQ, whose arguments
are variables. -/
abbrev Fact : Type := ℕ × List ℕ

/-- A database instance: a finite set of facts. -/
abbrev DB : Type := Finset Fact

/-- A data example `(I, a)`: a database instance together with a tuple of values. -/
abbrev DataExample : Type := DB × List ℕ

/-- A conjunctive query `q(x₁, …, x_k) :- α₁, …, αₙ`: the list of answer variables
`x₁, …, x_k` (repetitions allowed) and the list of body atoms, which use no constants. -/
structure CQ where
  head : List ℕ
  body : List Fact

/-- The measured input: an annotated CQ `(q, E)` with `E = (E⁺, E⁻)`. -/
structure Instance where
  query : CQ
  pos : Finset DataExample
  neg : Finset DataExample

/-- The fixed part: the bound on the number of examples `|E⁺| + |E⁻|`. -/
abbrev Param : Type := ℕ

/-! ### Semantics -/

/-- `a ∈ q(I)`: there is an assignment of values to the variables of `q` that maps
the answer variables to `a` and every body atom to a fact of `I`. -/
def Answers (q : CQ) (I : DB) (a : List ℕ) : Prop :=
  ∃ h : ℕ → ℕ, q.head.map h = a ∧ ∀ α ∈ q.body, (α.1, α.2.map h) ∈ I

/-- A schema, given as a set of pairs (relation symbol, arity). -/
abbrev Schema : Type := Set (ℕ × ℕ)

/-- A schema assigns a single arity to each relation symbol. -/
def Schema.Functional (S : Schema) : Prop :=
  ∀ p ∈ S, ∀ p' ∈ S, p.1 = p'.1 → p.2 = p'.2

/-- A database instance over the schema `S`. -/
def DB.Over (S : Schema) (I : DB) : Prop :=
  ∀ f ∈ I, (f.1, f.2.length) ∈ S

/-- `q` is a `k`-ary CQ over the schema `S`: it has `k` answer variables, all its atoms
use relation symbols of `S` with the right arity, and it is safe (every answer variable
occurs in some atom). -/
def CQ.IsCQ (S : Schema) (k : ℕ) (q : CQ) : Prop :=
  q.head.length = k ∧
  (∀ α ∈ q.body, (α.1, α.2.length) ∈ S) ∧
  ∀ x ∈ q.head, ∃ α ∈ q.body, x ∈ α.2

/-- `[[q]]`: the set of data examples `(I, a)` (with `I` over `S`, `a` a `k`-tuple)
such that `a ∈ q(I)`. -/
def denot (S : Schema) (k : ℕ) (q : CQ) : Set DataExample :=
  {e | e.1.Over S ∧ e.2.length = k ∧ Answers q e.1 e.2}

/-- Query containment `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for every database instance `I`
over `S`. -/
def Contained (S : Schema) (q₁ q₂ : CQ) : Prop :=
  ∀ I : DB, I.Over S → ∀ a : List ℕ, Answers q₁ I a → Answers q₂ I a

/-- Containment of difference (Definition 4.1): `q₁ ⪯^cod_q q₂` iff
`[[q]] ⊕ [[q₁]] ⊆ [[q]] ⊕ [[q₂]]`. -/
def CodLE (S : Schema) (k : ℕ) (q q₁ q₂ : CQ) : Prop :=
  symmDiff (denot S k q) (denot S k q₁) ⊆ symmDiff (denot S k q) (denot S k q₂)

/-- Strict version `q₁ ≺^cod_q q₂`: `q₁ ⪯_q q₂` and not `q₂ ⪯_q q₁`. -/
def CodLT (S : Schema) (k : ℕ) (q q₁ q₂ : CQ) : Prop :=
  CodLE S k q q₁ q₂ ∧ ¬ CodLE S k q q₂ q₁

/-- `q` fits `E = (E⁺, E⁻)`: `a ∈ q(I)` for all `(I, a) ∈ E⁺` and `a ∉ q(I)` for all
`(I, a) ∈ E⁻`. -/
def Fits (q : CQ) (pos neg : Finset DataExample) : Prop :=
  (∀ e ∈ pos, Answers q e.1 e.2) ∧ (∀ e ∈ neg, ¬ Answers q e.1 e.2)

/-! ### The input -/

/-- The arity `k` of the input query. -/
def Instance.arity (x : Instance) : ℕ := x.query.head.length

/-- The schema of the input: the relation symbols occurring in `(q, E)`, with the
arities with which they occur. -/
def Instance.schema (x : Instance) : Schema :=
  {p | (∃ α ∈ x.query.body, p = (α.1, α.2.length)) ∨
       (∃ e ∈ x.pos ∪ x.neg, ∃ f ∈ e.1, p = (f.1, f.2.length))}

/-- The input is a well-formed annotated CQ: each relation symbol is used with a single
arity, the input query is a (safe) CQ, and every example has the arity of the query. -/
def Instance.WellFormed (x : Instance) : Prop :=
  x.schema.Functional ∧
  x.query.IsCQ x.schema x.arity ∧
  ∀ e ∈ x.pos ∪ x.neg, e.2.length = x.arity

/-- Condition (i) of a ⪯-generalization for `(q, E)`: `q'` is a CQ (over the relation
symbols occurring in `(q, E)`, of the arity of `q`) that fits `E` and satisfies `q ⊆ q'`. -/
def Instance.GenCandidate (x : Instance) (q' : CQ) : Prop :=
  q'.IsCQ x.schema x.arity ∧ Fits q' x.pos x.neg ∧ Contained x.schema x.query q'

/-- `q'` is a ⪯^cod-generalization for `(q, E)`: it satisfies (i), and (ii) there is no
CQ `q''` satisfying (i) with `q'' ≺^cod_q q'`. -/
def Instance.IsCodGeneralization (x : Instance) (q' : CQ) : Prop :=
  x.GenCandidate q' ∧
  ¬ ∃ q'' : CQ, x.GenCandidate q'' ∧ CodLT x.schema x.arity x.query q'' q'

/-- Yes-instances of ⪯^cod-generalization-existence restricted to inputs with at most
`b` examples: the input is a well-formed annotated CQ with `|E⁺| + |E⁻| ≤ b`, and a
⪯^cod-generalization for it exists. -/
def IsYes (b : Param) (x : Instance) : Prop :=
  x.pos.card + x.neg.card ≤ b ∧
  x.WellFormed ∧
  ∃ q' : CQ, x.IsCodGeneralization q'

/-! ### Size -/

/-- Length of the binary representation of a natural number (`0` has length 1). -/
def bits (n : ℕ) : ℕ := max 1 n.size

/-- Size of a tuple: each entry in binary, plus one delimiter per entry and one for
the tuple. -/
def tupleSize (l : List ℕ) : ℕ := (l.map fun n => bits n + 1).sum + 1

/-- Size of a fact or atom: its relation symbol in binary plus its tuple of arguments. -/
def factSize (f : Fact) : ℕ := bits f.1 + tupleSize f.2

/-- Size of a database instance: the sum of the sizes of its facts, plus one. -/
def dbSize (I : DB) : ℕ := I.sum factSize + 1

/-- Size of a data example. -/
def exampleSize (e : DataExample) : ℕ := dbSize e.1 + tupleSize e.2

/-- Size of a CQ: its answer-variable tuple plus all its atoms. -/
def cqSize (q : CQ) : ℕ := tupleSize q.head + (q.body.map factSize).sum + 1

/-- Size of an input `(q, E)`. -/
def size (x : Instance) : ℕ :=
  cqSize x.query + x.pos.sum exampleSize + x.neg.sum exampleSize + 1

end Problem
