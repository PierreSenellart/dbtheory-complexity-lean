import Mathlib

/-!
# ⪯^edit-dist-repair-existence for a bounded number of examples

Decision problems of Theorem 5.15(2), second sentence, of ten Cate, Kolaitis and Lutz,
"Query Repairs" (ICDT 2025; Theorem 5.17(2) in the full version): given an annotated
CQ `(q, E)` whose collection of labeled examples `E = (E⁺, E⁻)` contains at most `b`
examples, is there a ⪯^edit-dist-repair for `(q, E)`?  The bound `b` is the fixed parameter.

Variables of CQs, values of database instances and relation symbols are all encoded
by natural numbers.
-/

namespace Problem

/-! ## Syntax -/

/-- A relational atom `R(u₁, …, uₙ)` of a CQ (the `uᵢ` are variables), or a fact
`R(a₁, …, aₙ)` of a database instance (the `aᵢ` are values). The relation symbol is `rel`,
the argument tuple is `args`; the arity of the atom is `args.length`. -/
structure Atom where
  rel : ℕ
  args : List ℕ
  deriving DecidableEq

/-- A conjunctive query `q(x₁, …, x_k) :- α₁, …, αₙ`: `head` is the sequence of answer
variables `x₁ … x_k`, `body` the sequence of atoms `α₁ … αₙ`. CQs have no constants. -/
structure CQ where
  head : List ℕ
  body : List Atom
  deriving DecidableEq

/-- A data example `(I, a)`: a database instance `I` (a finite set of facts) together with a
tuple `a` of values. -/
structure DataExample where
  facts : Finset Atom
  tuple : List ℕ
  deriving DecidableEq

/-- The fixed part of the input: the bound `b` on the number of examples. -/
def Param : Type := ℕ

/-- The measured part of the input: an annotated CQ `(q, E)` with `E = (E⁺, E⁻)`.
`query` is `q`, `pos` is the set `E⁺` of positive examples and `neg` the set `E⁻` of
negative examples. -/
structure Instance where
  query : CQ
  pos : Finset DataExample
  neg : Finset DataExample

/-! ## Size -/

/-- Length of the binary representation of a natural number (`0` has length `1`). -/
def numBits (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a list of numbers: each entry by its binary length, plus one separator each. -/
def listSize (l : List ℕ) : ℕ := (l.map fun n => numBits n + 1).sum

/-- Size of an atom / fact: relation symbol plus argument tuple. -/
def atomSize (α : Atom) : ℕ := 1 + numBits α.rel + listSize α.args

/-- Size of a CQ: answer-variable tuple plus all body atoms. -/
def cqSize (q : CQ) : ℕ := 1 + listSize q.head + (q.body.map atomSize).sum

/-- Size of a data example: all facts plus the distinguished tuple. -/
def exampleSize (e : DataExample) : ℕ := 1 + listSize e.tuple + ∑ α ∈ e.facts, atomSize α

/-- Size of an instance: size of the query plus the sizes of all examples. -/
def size (x : Instance) : ℕ :=
  cqSize x.query + (∑ e ∈ x.pos, exampleSize e) + (∑ e ∈ x.neg, exampleSize e)

/-! ## Semantics -/

/-- Apply a map to every argument of an atom (variable renaming / homomorphic image). -/
def Atom.map (f : ℕ → ℕ) (α : Atom) : Atom := ⟨α.rel, α.args.map f⟩

/-- The active domain `adom(I)` of a set of facts. -/
def adom (I : Finset Atom) : Set ℕ := {v | ∃ α ∈ I, v ∈ α.args}

/-- `h` is a homomorphism `(I, a) → (J, b)`: it preserves all facts and maps `a` to `b`. -/
def IsHom (h : ℕ → ℕ) (I : Finset Atom) (a : List ℕ) (J : Finset Atom) (b : List ℕ) : Prop :=
  (∀ α ∈ I, α.map h ∈ J) ∧ a.map h = b

/-- `(I, a) → (J, b)`: some homomorphism exists. -/
def HomTo (I : Finset Atom) (a : List ℕ) (J : Finset Atom) (b : List ℕ) : Prop :=
  ∃ h : ℕ → ℕ, IsHom h I a J b

/-- The data example `(I, a)` is a core: every homomorphism `(I, a) → (I, a)` is surjective
(onto `adom(I)`). -/
def IsCoreExample (I : Finset Atom) (a : List ℕ) : Prop :=
  ∀ h : ℕ → ℕ, IsHom h I a I a → ∀ v ∈ adom I, ∃ u ∈ adom I, h u = v

/-- `(C, a)` is a core of the data example `(I, a)`: `C ⊆ I`, `(C, a)` is a core, and
`(I, a)`, `(C, a)` are homomorphically equivalent. -/
def IsCoreOf (C I : Finset Atom) (a : List ℕ) : Prop :=
  C ⊆ I ∧ IsCoreExample C a ∧ HomTo I a C a ∧ HomTo C a I a

/-- The set of facts of the canonical example `e_q = (I_q, ⟨x₁, …, x_k⟩)` of a CQ `q`:
its body atoms, read as facts over the variables. -/
def CQ.canonicalFacts (q : CQ) : Finset Atom := q.body.toFinset

/-- `a ∈ q(I)`: some assignment of values to the variables maps every body atom of `q` to
a fact of `I` and the answer variables to `a`. -/
def CQ.Answers (q : CQ) (I : Finset Atom) (a : List ℕ) : Prop :=
  ∃ h : ℕ → ℕ, (∀ α ∈ q.body, α.map h ∈ I) ∧ q.head.map h = a

/-- `q` fits `E = (E⁺, E⁻)`: `a ∈ q(I)` for each `(I, a) ∈ E⁺` and `a ∉ q(I)` for each
`(I, a) ∈ E⁻`. -/
def CQ.Fits (q : CQ) (pos neg : Finset DataExample) : Prop :=
  (∀ e ∈ pos, q.Answers e.facts e.tuple) ∧ (∀ e ∈ neg, ¬ q.Answers e.facts e.tuple)

/-- Safety condition: each answer variable occurs in at least one body atom. -/
def CQ.Safe (q : CQ) : Prop := ∀ x ∈ q.head, ∃ α ∈ q.body, x ∈ α.args

/-! ## Edit distance (Definition 5.4) -/

/-- The values `|core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|`, for `ρ` a bijective variable renaming with
`ρ(yᵢ) = xᵢ` (where `x` and `y` are the answer variables of `q₁` and `q₂`). -/
def editDistValues (q₁ q₂ : CQ) : Set ℕ :=
  {n | ∃ (C₁ C₂ : Finset Atom) (ρ : Equiv.Perm ℕ),
    IsCoreOf C₁ q₁.canonicalFacts q₁.head ∧ IsCoreOf C₂ q₂.canonicalFacts q₂.head ∧
    q₂.head.map ρ = q₁.head ∧
    n = (symmDiff C₁ (C₂.image (Atom.map ρ))).card}

/-- `edit-dist(q₁, q₂)`: the minimum of `editDistValues q₁ q₂`. -/
noncomputable def editDist (q₁ q₂ : CQ) : ℕ := sInf (editDistValues q₁ q₂)

/-- The proximity pre-order `⪯^edit-dist` (Definition 5.2): `q' ⪯_q q''` iff
`edit-dist(q, q') ≤ edit-dist(q, q'')`. -/
def EditDistLE (q q' q'' : CQ) : Prop := editDist q q' ≤ editDist q q''

/-- The strict part `q' ≺_q q''`: `q' ⪯_q q''` and not `q'' ⪯_q q'`. -/
def EditDistLT (q q' q'' : CQ) : Prop := EditDistLE q q' q'' ∧ ¬ EditDistLE q q'' q'

/-! ## Well-formed inputs and repairs -/

/-- All atoms occurring in the annotated CQ: the body atoms of the query and the facts of
all positive and negative examples. -/
def Instance.Atoms (x : Instance) : Set Atom :=
  {α | α ∈ x.query.body ∨ (∃ e ∈ x.pos, α ∈ e.facts) ∨ (∃ e ∈ x.neg, α ∈ e.facts)}

/-- Well-formedness of an input: the query is safe and its answer variables are
repetition-free; every example tuple has the arity `k` of the query; and every relation
symbol is used with a single arity throughout `(q, E)` (so that `(q, E)` is over a schema). -/
def Instance.WellFormed (x : Instance) : Prop :=
  x.query.Safe ∧ x.query.head.Nodup ∧
  (∀ e ∈ x.pos, e.tuple.length = x.query.head.length) ∧
  (∀ e ∈ x.neg, e.tuple.length = x.query.head.length) ∧
  (∀ α ∈ x.Atoms, ∀ β ∈ x.Atoms, α.rel = β.rel → α.args.length = β.args.length)

/-- The CQs that are candidate repairs for `(q, E)`: safe CQs of the arity of `q` with a
repetition-free sequence of answer variables, using only relation symbols occurring in
`(q, E)` (with their arity in `(q, E)`). -/
def Instance.Candidate (x : Instance) (q' : CQ) : Prop :=
  q'.Safe ∧ q'.head.Nodup ∧ q'.head.length = x.query.head.length ∧
  ∀ α ∈ q'.body, ∃ β ∈ x.Atoms, β.rel = α.rel ∧ β.args.length = α.args.length

/-- `q'` is a ⪯^edit-dist-repair for `(q, E)`: `q'` is a candidate that fits `E`, and there
is no candidate `q''` fitting `E` with `q'' ≺_q q'`. -/
def Instance.IsRepair (x : Instance) (q' : CQ) : Prop :=
  x.Candidate q' ∧ q'.Fits x.pos x.neg ∧
  ¬ ∃ q'' : CQ, x.Candidate q'' ∧ q''.Fits x.pos x.neg ∧ EditDistLT x.query q'' q'

/-- The number of examples `|E⁺| + |E⁻|`. -/
def Instance.numExamples (x : Instance) : ℕ := x.pos.card + x.neg.card

/-- Yes-instances of ⪯^edit-dist-repair-existence restricted to inputs with at most `b`
examples: the input is well formed, has at most `b` examples, and a ⪯^edit-dist-repair for
`(q, E)` exists. -/
def IsYes (b : Param) (x : Instance) : Prop :=
  x.WellFormed ∧ x.numExamples ≤ (b : ℕ) ∧ ∃ q' : CQ, x.IsRepair q'

end Problem
