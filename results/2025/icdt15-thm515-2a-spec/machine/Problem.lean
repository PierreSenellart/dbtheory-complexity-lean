import Mathlib

/-!
# ⪯^edit-dist-specialization-existence

The decision problem ⪯^edit-dist-specialization-existence from
ten Cate, Kolaitis, Lutz, *Query Repairs* (ICDT 2025, Theorem 5.15;
full version Theorem 5.17):

* Input: an annotated CQ `(q, E)`, i.e. a conjunctive query `q` together with a
  collection `E = (E⁺, E⁻)` of labeled data examples of the same arity.
* Output: Yes iff there is a ⪯^edit-dist-specialization for `(q, E)`.

Relation symbols, variables and values are encoded by natural numbers.
-/

namespace Problem

/-- An atom `R(u₁, …, uₙ)` (of a CQ) or a fact `R(a₁, …, aₙ)` (of a database
instance): a relation symbol together with its list of arguments. In atoms the
arguments are variables, in facts they are values; both are natural numbers. -/
abbrev Atom : Type := ℕ × List ℕ

/-- A conjunctive query `q(x₁, …, x_k) :- α₁, …, αₙ`, given by its sequence of
answer variables `head = [x₁, …, x_k]` and its list of body atoms. CQs contain
no constants. -/
structure CQ where
  head : List ℕ
  body : List Atom
  deriving DecidableEq

/-- A data example `(I, a)`: a database instance `I` (a finite set of facts, given
as a list) together with a tuple `a` of values. -/
structure DataExample where
  facts : List Atom
  tuple : List ℕ
  deriving DecidableEq

/-- An instance of ⪯^edit-dist-specialization-existence: an annotated CQ `(q, E)`
with `E = (E⁺, E⁻)`; `pos` lists the positive examples `E⁺` and `neg` the negative
examples `E⁻`. -/
structure Instance where
  query : CQ
  pos : List DataExample
  neg : List DataExample
  deriving DecidableEq

/-! ## Size -/

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def bits (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of an atom or fact: its relation symbol and arguments, written in binary. -/
def atomSize (f : Atom) : ℕ := 1 + bits f.1 + (f.2.map bits).sum

/-- Size of a list of atoms or facts. -/
def atomsSize (l : List Atom) : ℕ := (l.map atomSize).sum

/-- Size of a CQ: its answer variables and its atoms. -/
def CQ.size (q : CQ) : ℕ := 1 + (q.head.map bits).sum + atomsSize q.body

/-- Size of a data example: its facts and its tuple of values. -/
def DataExample.size (e : DataExample) : ℕ :=
  1 + atomsSize e.facts + (e.tuple.map bits).sum

/-- Size of an instance: the total size of the query and all labeled examples, with
every number (relation symbol, variable, value) counted by its binary length. -/
def size (x : Instance) : ℕ :=
  1 + x.query.size + (x.pos.map DataExample.size).sum + (x.neg.map DataExample.size).sum

/-! ## Homomorphisms, query answers, fitting, containment -/

/-- The active domain `adom(I)`: the values occurring in the facts of `I`. -/
def adom (I : Finset Atom) : Set ℕ := {v | ∃ f ∈ I, v ∈ f.2}

/-- `h` is a homomorphism from the data example `(I, a)` to the data example
`(J, b)`: it preserves all facts and maps `a` to `b`. -/
def IsHom (I : Finset Atom) (a : List ℕ) (J : Finset Atom) (b : List ℕ) (h : ℕ → ℕ) :
    Prop :=
  (∀ f ∈ I, (f.1, f.2.map h) ∈ J) ∧ a.map h = b

/-- The canonical instance `I_q` of a CQ: its atoms viewed as facts over the
variables. The canonical example `e_q` is `(I_q, head)`. -/
def CQ.canonical (q : CQ) : Finset Atom := q.body.toFinset

/-- `a ∈ q(I)`: there is an assignment of values to the variables of `q` that maps
every atom of `q` to a fact of `I` and the answer variables to `a`. -/
def Answers (q : CQ) (I : Finset Atom) (a : List ℕ) : Prop :=
  ∃ h : ℕ → ℕ, IsHom q.canonical q.head I a h

/-- `q` fits `E = (E⁺, E⁻)`: `a ∈ q(I)` for each `(I, a) ∈ E⁺` and `a ∉ q(I)` for
each `(I, a) ∈ E⁻`. -/
def Fits (q : CQ) (pos neg : List DataExample) : Prop :=
  (∀ e ∈ pos, Answers q e.facts.toFinset e.tuple) ∧
  (∀ e ∈ neg, ¬ Answers q e.facts.toFinset e.tuple)

/-- Query containment `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for every database instance `I`. -/
def Contained (q₁ q₂ : CQ) : Prop :=
  ∀ (I : Finset Atom) (a : List ℕ), Answers q₁ I a → Answers q₂ I a

/-! ## Cores and edit distance -/

/-- The data example `(I, a)` is a core: every homomorphism from `(I, a)` to itself
is surjective (onto `adom(I)`). -/
def IsCore (I : Finset Atom) (a : List ℕ) : Prop :=
  ∀ h : ℕ → ℕ, IsHom I a I a h → ∀ v ∈ adom I, ∃ u ∈ adom I, h u = v

/-- `(C, a)` is a core of the data example `(I, a)`: `C` is a subinstance of `I`,
`(C, a)` is a core, and `(C, a)` and `(I, a)` are homomorphically equivalent. -/
def IsCoreOf (C I : Finset Atom) (a : List ℕ) : Prop :=
  C ⊆ I ∧ IsCore C a ∧ (∃ h, IsHom I a C a h) ∧ (∃ h, IsHom C a I a h)

/-- Applying a variable renaming `ρ` to a set of atoms. -/
def rename (ρ : ℕ → ℕ) (C : Finset Atom) : Finset Atom :=
  C.image fun f => (f.1, f.2.map ρ)

/-- Edit distance (Definition 5.4): for `q₁(x₁, …, x_k)` and `q₂(y₁, …, y_k)`,
`edit-dist(q₁, q₂)` is the minimum, over bijective variable renamings `ρ` with
`ρ(yᵢ) = xᵢ`, of `|core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|`, where `⊕` is the symmetric
difference of the sets of facts. The cores are taken as any cores of the canonical
examples. -/
noncomputable def editDist (q₁ q₂ : CQ) : ℕ :=
  sInf {d : ℕ | ∃ (C₁ C₂ : Finset Atom) (ρ : Equiv.Perm ℕ),
    IsCoreOf C₁ q₁.canonical q₁.head ∧ IsCoreOf C₂ q₂.canonical q₂.head ∧
    q₂.head.map ρ = q₁.head ∧
    ((C₁ \ rename ρ C₂) ∪ (rename ρ C₂ \ C₁)).card = d}

/-- The proximity pre-order `⪯^edit-dist` (Definition 5.2):
`q₁ ⪯_q q₂` iff `edit-dist(q, q₁) ≤ edit-dist(q, q₂)`. -/
def EditLe (q q₁ q₂ : CQ) : Prop := editDist q q₁ ≤ editDist q q₂

/-- Strict part: `q₁ ≺_q q₂` iff `q₁ ⪯_q q₂` and not `q₂ ⪯_q q₁`. -/
def EditLt (q q₁ q₂ : CQ) : Prop := EditLe q q₁ q₂ ∧ ¬ EditLe q q₂ q₁

/-! ## Well-formed inputs and the query language -/

/-- All atoms and facts occurring in the annotated CQ `(q, E)`. -/
def Instance.allAtoms (x : Instance) : List Atom :=
  x.query.body ++ (x.pos.flatMap DataExample.facts) ++ (x.neg.flatMap DataExample.facts)

/-- The atom `α` is over the schema `S` of relation symbols occurring in `(q, E)`
(Remark 3.1): its relation symbol occurs in `(q, E)` with the same arity. -/
def Instance.InSchema (x : Instance) (α : Atom) : Prop :=
  ∃ β ∈ x.allAtoms, β.1 = α.1 ∧ β.2.length = α.2.length

/-- A CQ is safe: every answer variable occurs in some atom of the body. -/
def CQ.Safe (q : CQ) : Prop := ∀ v ∈ q.head, ∃ α ∈ q.body, v ∈ α.2

/-- The query language `L` for an instance: the CQs over the schema of `(q, E)`,
of the arity of `q`, that are safe and whose sequence of answer variables is
repetition-free (the restriction of Section 5). -/
def Instance.InL (x : Instance) (q' : CQ) : Prop :=
  q'.head.length = x.query.head.length ∧ q'.head.Nodup ∧ q'.Safe ∧
  ∀ α ∈ q'.body, x.InSchema α

/-- Well-formedness of the input annotated CQ `(q, E)`: every relation symbol is
used with a single arity, `q` is a safe CQ with a repetition-free sequence of
answer variables, and all examples have the arity of `q`. -/
def Instance.WellFormed (x : Instance) : Prop :=
  (∀ α ∈ x.allAtoms, ∀ β ∈ x.allAtoms, α.1 = β.1 → α.2.length = β.2.length) ∧
  x.query.head.Nodup ∧ x.query.Safe ∧
  ∀ e ∈ x.pos ++ x.neg, e.tuple.length = x.query.head.length

/-- Condition (i) of a specialization: `q'` fits `E` and `q' ⊆ q`. -/
def Instance.FitsBelow (x : Instance) (q' : CQ) : Prop :=
  Fits q' x.pos x.neg ∧ Contained q' x.query

/-- `q'` is a ⪯^edit-dist-specialization for `(q, E)`: `q' ∈ L`, `q'` fits `E`,
`q' ⊆ q`, and there is no `q'' ∈ L` that fits `E` with `q'' ⊆ q` and
`q'' ≺_q q'`. -/
def Instance.IsSpecialization (x : Instance) (q' : CQ) : Prop :=
  x.InL q' ∧ x.FitsBelow q' ∧
  ¬ ∃ q'' : CQ, x.InL q'' ∧ x.FitsBelow q'' ∧ EditLt x.query q'' q'

/-- Yes-instances of ⪯^edit-dist-specialization-existence: the input is a
well-formed annotated CQ `(q, E)` and there is a ⪯^edit-dist-specialization for
`(q, E)`. -/
def IsYes (x : Instance) : Prop :=
  x.WellFormed ∧ ∃ q' : CQ, x.IsSpecialization q'

end Problem
