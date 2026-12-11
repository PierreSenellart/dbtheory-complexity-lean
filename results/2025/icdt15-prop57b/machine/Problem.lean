import Mathlib

/-!
# Testing `edit-dist(q₁, q₂) ≤ n` for conjunctive queries

Formalization of the decision problem of Proposition 5.7 of
ten Cate, Kolaitis, Lutz, *Query Repairs*: on input two conjunctive queries
`q₁, q₂` and a natural number `n`, decide whether `edit-dist(q₁, q₂) ≤ n`
(Definition 5.4).  The promise is that both input queries are cores.

Variables and relation symbols are represented by natural numbers.
-/

namespace Problem

/-- A relational atom `R(v₁, …, vₘ)`: a relation symbol together with the list of
its arguments, all of which are variables (CQs have no constants).  The arity of
the atom is the length of `args`.  Atoms are also used as facts of database
instances whose values are variables (canonical examples). -/
structure Atom where
  rel : ℕ
  args : List ℕ
  deriving DecidableEq, Repr

/-- A conjunctive query `q(x₁, …, xₖ) :- α₁, …, αₘ`: the sequence of answer
variables `head = [x₁, …, xₖ]` and the list of body atoms `body = [α₁, …, αₘ]`. -/
structure CQ where
  head : List ℕ
  body : List Atom
  deriving DecidableEq, Repr

/-- An input of the problem: two CQs `q₁`, `q₂` and the bound `n`. -/
structure Instance where
  q1 : CQ
  q2 : CQ
  n : ℕ
  deriving DecidableEq, Repr

/-! ## Size -/

/-- Length of the binary representation of a natural number (`0` has length 1). -/
def binLen (m : ℕ) : ℕ := max 1 (Nat.size m)

/-- Size of an atom: its relation symbol and each of its arguments, written in
binary, plus one for the delimiter. -/
def Atom.size (a : Atom) : ℕ := binLen a.rel + (a.args.map binLen).sum + 1

/-- Size of a CQ: the answer variables written in binary, plus the sizes of the
body atoms, plus one. -/
def CQ.size (q : CQ) : ℕ := (q.head.map binLen).sum + (q.body.map Atom.size).sum + 1

/-- Size of an instance: sizes of both queries plus the binary length of `n`. -/
def size (I : Instance) : ℕ := I.q1.size + I.q2.size + binLen I.n

/-! ## Data examples, homomorphisms, cores -/

/-- Applying a map on variables to an atom. -/
def Atom.rename (f : ℕ → ℕ) (a : Atom) : Atom := ⟨a.rel, a.args.map f⟩

/-- The database instance `I_q` of the canonical example `e_q = (I_q, x)` of a CQ:
its facts are the atoms of the body of `q` (as a set). -/
def CQ.canonicalInstance (q : CQ) : Finset Atom := q.body.toFinset

/-- Active domain of a (finite) database instance whose values are variables. -/
def adom (I : Finset Atom) : Set ℕ := {v | ∃ a ∈ I, v ∈ a.args}

/-- `h` is a homomorphism of data examples `(I, a) → (J, b)`: it maps every fact of
`I` to a fact of `J` and maps the tuple `a` to the tuple `b`.  Only the values of
`h` on `adom I` (and on `a`) matter. -/
def IsHom (h : ℕ → ℕ) (I : Finset Atom) (a : List ℕ) (J : Finset Atom) (b : List ℕ) :
    Prop :=
  (∀ α ∈ I, α.rename h ∈ J) ∧ a.map h = b

/-- A data example `(I, a)` is a core if every homomorphism `(I, a) → (I, a)` is
surjective (onto `adom I`). -/
def IsCoreExample (I : Finset Atom) (a : List ℕ) : Prop :=
  ∀ h : ℕ → ℕ, IsHom h I a I a → ∀ v ∈ adom I, ∃ u ∈ adom I, h u = v

/-- `C` is a core of the data example `(I, a)`: `C ⊆ I` is a subinstance such that
`(C, a)` is a core and `(I, a)`, `(C, a)` are homomorphically equivalent (the
direction `(C, a) → (I, a)` is given by the identity since `C ⊆ I`). -/
def IsCoreOf (C I : Finset Atom) (a : List ℕ) : Prop :=
  C ⊆ I ∧ IsCoreExample C a ∧ ∃ h : ℕ → ℕ, IsHom h I a C a

/-- A CQ `q` is a core if its canonical example `e_q` is a core. -/
def CQ.IsCore (q : CQ) : Prop := IsCoreExample q.canonicalInstance q.head

/-! ## Edit distance (Definition 5.4) -/

/-- Symmetric difference `e₁ ⊕ e₂` of the fact sets of two examples. -/
def symmDiffFacts (I J : Finset Atom) : Finset Atom := (I \ J) ∪ (J \ I)

/-- The values `|core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|`, where `ρ` ranges over bijective
variable renamings with `ρ(yᵢ) = xᵢ` (`x` the answer variables of `q₁`, `y` those
of `q₂`), and where `core(e_{qᵢ})` ranges over the cores of the canonical examples. -/
def editDistCandidates (q1 q2 : CQ) : Set ℕ :=
  {d | ∃ C1 C2 : Finset Atom,
        IsCoreOf C1 q1.canonicalInstance q1.head ∧
        IsCoreOf C2 q2.canonicalInstance q2.head ∧
        ∃ ρ : Equiv.Perm ℕ, q2.head.map ρ = q1.head ∧
          d = (symmDiffFacts C1 (C2.image (Atom.rename ρ))).card}

/-- `edit-dist(q₁, q₂)` (Definition 5.4): the minimum of `editDistCandidates q1 q2`. -/
noncomputable def editDist (q1 q2 : CQ) : ℕ := sInf (editDistCandidates q1 q2)

/-! ## Well-formedness of inputs -/

/-- Safety condition: each answer variable occurs in at least one body atom. -/
def CQ.Safe (q : CQ) : Prop := ∀ x ∈ q.head, ∃ α ∈ q.body, x ∈ α.args

/-- Inputs are well formed: `q₁`, `q₂` are safe CQs of the same arity, their
sequences of answer variables are repetition-free (standing restriction of
Section 5), and they are over a common schema, i.e. each relation symbol is used
with a single arity throughout both queries. -/
def WellFormed (I : Instance) : Prop :=
  I.q1.head.length = I.q2.head.length ∧
  I.q1.head.Nodup ∧ I.q2.head.Nodup ∧
  I.q1.Safe ∧ I.q2.Safe ∧
  ∀ α ∈ I.q1.body ++ I.q2.body, ∀ β ∈ I.q1.body ++ I.q2.body,
    α.rel = β.rel → α.args.length = β.args.length

/-! ## The problem -/

/-- Yes-instances: well-formed inputs with `edit-dist(q₁, q₂) ≤ n`. -/
def IsYes (I : Instance) : Prop := WellFormed I ∧ editDist I.q1 I.q2 ≤ I.n

/-- The promise: both input queries are cores. -/
def Promise (I : Instance) : Prop := I.q1.IsCore ∧ I.q2.IsCore

end Problem
