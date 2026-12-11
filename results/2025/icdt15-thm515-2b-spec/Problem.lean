import Mathlib

/-!
# ⪯^edit-dist-specialization-existence, for a bounded number of examples

Ten Cate, Kolaitis, Lutz, *Query Repairs* (ICDT 2025), Section 3 (query repairs,
generalizations, specializations, Remark 3.1, the algorithmic problems), Section 5.1
(edit distance for CQs, Definition 5.4, and the induced pre-order of Definition 5.2),
Theorem 5.15 item 2 together with the closing sentence of the theorem.

The decision problem: given an annotated CQ `(q, E)`, is there a
⪯^edit-dist-specialization for `(q, E)`?  The family is indexed by the fixed query arity
and by the bound on the number of examples.

Encoding conventions.
* Relation symbols, values (constants of database instances) and variables of CQs are
  natural numbers.
* A fact / atom `R(a₁, …, aₙ)` is a relation symbol together with its list of arguments;
  the arity of the occurrence is the length of the list.
* A database instance is a finite set of facts, given as a list (order and repetitions
  are irrelevant: only membership is used).
-/

namespace Problem

/-- A fact `R(a₁, …, aₙ)` of a database instance, or an atom `R(x₁, …, xₙ)` of a CQ
(values and variables are both natural numbers). -/
structure Fact where
  rel : ℕ
  args : List ℕ
  deriving DecidableEq

/-- Apply a map to all arguments of a fact. -/
def Fact.map (h : ℕ → ℕ) (f : Fact) : Fact := ⟨f.rel, f.args.map h⟩

/-- A data example `(I, a)`: a database instance `I` (a finite set of facts, given as a list)
together with a tuple `a` of values. -/
structure DataExample where
  facts : List Fact
  tuple : List ℕ

/-- A conjunctive query `q(x₁, …, x_k) :- α₁, …, αₙ`: the sequence of answer variables and
the list of body atoms (relational atoms without constants). -/
structure CQ where
  head : List ℕ
  body : List Fact

/-- A collection of labeled examples `E = (E⁺, E⁻)`. -/
structure Examples where
  pos : List DataExample
  neg : List DataExample

/-- The measured input: an annotated CQ `(q, E)`. -/
structure Instance where
  query : CQ
  examples : Examples

/-- The fixed part: the (constant) query arity `k` assumed in all complexity analyses of the
paper, and the bound on the number of examples. -/
structure Param where
  arity : ℕ
  maxExamples : ℕ

/-! ## Size -/

/-- Length of the binary representation of a natural number (at least one bit). -/
def natSize (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a list: one unit per entry plus the sizes of the entries. -/
def listSize {α : Type} (s : α → ℕ) (l : List α) : ℕ := l.length + (l.map s).sum

def Fact.size (f : Fact) : ℕ := 1 + natSize f.rel + listSize natSize f.args

def DataExample.size (e : DataExample) : ℕ :=
  1 + listSize Fact.size e.facts + listSize natSize e.tuple

def CQ.size (q : CQ) : ℕ := 1 + listSize natSize q.head + listSize Fact.size q.body

/-- Size of an annotated CQ: total size of the query and of all examples, every number
being counted by the length of its binary representation. -/
def size (x : Instance) : ℕ :=
  x.query.size + listSize DataExample.size x.examples.pos +
    listSize DataExample.size x.examples.neg

/-! ## Semantics of CQs -/

/-- Values occurring in a set of facts (active domain). -/
def InAdom (I : Finset Fact) (v : ℕ) : Prop := ∃ f ∈ I, v ∈ f.args

/-- `a ∈ q(I)`: some assignment of values to the variables of `q` maps every atom of `q`
to a fact of `I` and the answer variables to `a`. -/
def Answer (q : CQ) (I : List Fact) (a : List ℕ) : Prop :=
  ∃ h : ℕ → ℕ, (∀ f ∈ q.body, f.map h ∈ I) ∧ q.head.map h = a

/-- `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for every database instance `I`. -/
def Contained (q₁ q₂ : CQ) : Prop :=
  ∀ (I : List Fact) (a : List ℕ), Answer q₁ I a → Answer q₂ I a

/-- `q` fits `E = (E⁺, E⁻)`. -/
def Fits (q : CQ) (E : Examples) : Prop :=
  (∀ e ∈ E.pos, Answer q e.facts e.tuple) ∧ (∀ e ∈ E.neg, ¬ Answer q e.facts e.tuple)

/-- Safety condition: each answer variable occurs in some atom. -/
def Safe (q : CQ) : Prop := ∀ x ∈ q.head, ∃ f ∈ q.body, x ∈ f.args

/-! ## Homomorphisms, cores, edit distance -/

/-- `h` is a homomorphism from the data example `(I, a)` to `(J, b)`. -/
def IsHom (I : Finset Fact) (a : List ℕ) (J : Finset Fact) (b : List ℕ) (h : ℕ → ℕ) :
    Prop :=
  (∀ f ∈ I, f.map h ∈ J) ∧ a.map h = b

/-- The data example `(C, a)` is a core: every homomorphism `(C, a) → (C, a)` is surjective
(onto the active domain of `C`). -/
def IsCoreExample (C : Finset Fact) (a : List ℕ) : Prop :=
  ∀ h : ℕ → ℕ, IsHom C a C a h → ∀ v, InAdom C v → ∃ u, InAdom C u ∧ h u = v

/-- The facts of the canonical example `e_q` of `q`. -/
def canonical (q : CQ) : Finset Fact := q.body.toFinset

/-- `C` is (a choice of) the core of the canonical example `e_q = (I_q, x)`: a subinstance
`C ⊆ I_q` such that `(C, x)` is a core and `(C, x)` is homomorphically equivalent to
`(I_q, x)`. -/
def IsCoreOf (q : CQ) (C : Finset Fact) : Prop :=
  C ⊆ canonical q ∧ IsCoreExample C q.head ∧
    (∃ h, IsHom (canonical q) q.head C q.head h) ∧
    (∃ h, IsHom C q.head (canonical q) q.head h)

/-- Renaming the variables of a set of atoms. -/
def rename (ρ : Equiv.Perm ℕ) (C : Finset Fact) : Finset Fact := C.image (Fact.map ρ)

/-- `edit-dist(q₁, q₂) ≤ n` (Definition 5.4): for `q₁(x₁,…,x_k)` and `q₂(y₁,…,y_k)`,
there is a bijective variable renaming `ρ` with `ρ(yᵢ) = xᵢ` such that
`|core(e_{q₁}) ⊕ ρ(core(e_{q₂}))| ≤ n`. -/
def EditDistLE (q₁ q₂ : CQ) (n : ℕ) : Prop :=
  ∃ C₁ C₂ : Finset Fact, IsCoreOf q₁ C₁ ∧ IsCoreOf q₂ C₂ ∧
    ∃ ρ : Equiv.Perm ℕ, q₂.head.map ρ = q₁.head ∧
      ((C₁ \ rename ρ C₂) ∪ (rename ρ C₂ \ C₁)).card ≤ n

/-- `q' ⪯^edit-dist_q q''`, i.e. `edit-dist(q, q') ≤ edit-dist(q, q'')` (Definition 5.2). -/
def EditLE (q q' q'' : CQ) : Prop :=
  ∀ n, EditDistLE q q'' n → EditDistLE q q' n

/-- `q' ≺^edit-dist_q q''`. -/
def EditLT (q q' q'' : CQ) : Prop := EditLE q q' q'' ∧ ¬ EditLE q q'' q'

/-! ## Specializations -/

/-- All facts and atoms occurring in the annotated CQ `(q, E)`. -/
def allFacts (x : Instance) : List Fact :=
  x.query.body ++ (x.examples.pos.flatMap DataExample.facts) ++
    (x.examples.neg.flatMap DataExample.facts)

/-- The relation symbols (with their arities) occurring in `(q, E)`. -/
def symbols (x : Instance) : List (ℕ × ℕ) :=
  (allFacts x).map fun f => (f.rel, f.args.length)

/-- The query language considered for `(q, E)`: CQs over the relation symbols occurring in
`(q, E)` (Remark 3.1), of the same arity as `q`, safe, and with a repetition-free sequence
of answer variables (Section 5.1). -/
def Candidate (x : Instance) (q' : CQ) : Prop :=
  q'.head.length = x.query.head.length ∧ q'.head.Nodup ∧ Safe q' ∧
    ∀ f ∈ q'.body, (f.rel, f.args.length) ∈ symbols x

/-- Condition (i) of a specialization: `q'` fits `E` and `q' ⊆ q`. -/
def SpecCond (x : Instance) (q' : CQ) : Prop :=
  Fits q' x.examples ∧ Contained q' x.query

/-- `q'` is a ⪯^edit-dist-specialization for `(q, E)`. -/
def IsEditDistSpecialization (x : Instance) (q' : CQ) : Prop :=
  Candidate x q' ∧ SpecCond x q' ∧
    ¬ ∃ q'', Candidate x q'' ∧ SpecCond x q'' ∧ EditLT x.query q'' q'

/-- Well-formedness of the input for the given fixed part: `q` is a safe CQ of arity
`p.arity` with repetition-free answer variables, every relation symbol is used with a single
arity throughout `(q, E)`, all examples have arity `p.arity`, and there are at most
`p.maxExamples` examples in total. -/
def WellFormed (p : Param) (x : Instance) : Prop :=
  x.query.head.length = p.arity ∧ x.query.head.Nodup ∧ Safe x.query ∧
    (∀ f ∈ allFacts x, ∀ g ∈ allFacts x, f.rel = g.rel → f.args.length = g.args.length) ∧
    (∀ e ∈ x.examples.pos ++ x.examples.neg, e.tuple.length = p.arity) ∧
    x.examples.pos.length + x.examples.neg.length ≤ p.maxExamples

/-- Yes-instances of ⪯^edit-dist-specialization-existence (for the given arity and bound on
the number of examples): there is a ⪯^edit-dist-specialization for `(q, E)`. -/
def IsYes (p : Param) (x : Instance) : Prop :=
  WellFormed p x ∧ ∃ q', IsEditDistSpecialization x q'

end Problem
