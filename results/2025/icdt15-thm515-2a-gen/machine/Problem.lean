import Mathlib

/-!
# ⪯^edit-dist-generalization-existence

Input: an annotated CQ `(q, E)`, i.e. a conjunctive query `q` together with a
collection `E = (E⁺, E⁻)` of labeled data examples.
Output: Yes iff there is a ⪯^edit-dist-generalization for `(q, E)`.

(ten Cate, Kolaitis, Lutz, "Query Repairs"; Sections 2, 3 and 5.1.)
-/

namespace Problem

/-- A relational atom / fact `R(a₁, …, aₙ)`: a relation symbol (a natural number)
applied to a list of arguments. In a CQ the arguments are variables, in a database
instance they are values; both are natural numbers. -/
structure Atom where
  rel : ℕ
  args : List ℕ
  deriving DecidableEq

/-- A conjunctive query `q(x₁, …, x_k) :- α₁, …, αₙ` (no constants). -/
structure CQ where
  /-- the sequence of answer variables `x₁, …, x_k` -/
  head : List ℕ
  /-- the body atoms `α₁, …, αₙ` -/
  body : List Atom
  deriving DecidableEq

/-- A data example `(I, a)`: a database instance (a finite set of facts, given as
a list) together with a tuple of values. -/
structure DataExample where
  facts : List Atom
  tuple : List ℕ
  deriving DecidableEq

/-- An instance of the problem: an annotated CQ `(q, E)` with `E = (E⁺, E⁻)`. -/
structure Instance where
  query : CQ
  pos : List DataExample
  neg : List DataExample
  deriving DecidableEq

/-! ### Size -/

/-- Length of the binary representation of a natural number. -/
def bitLen (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of an atom: one for the atom, plus the binary length of its relation
symbol and of each argument. -/
def Atom.size (a : Atom) : ℕ :=
  1 + bitLen a.rel + (a.args.map bitLen).sum

/-- Size of a CQ. -/
def CQ.size (q : CQ) : ℕ :=
  1 + (q.head.map bitLen).sum + (q.body.map Atom.size).sum

/-- Size of a data example. -/
def DataExample.size (e : DataExample) : ℕ :=
  1 + (e.tuple.map bitLen).sum + (e.facts.map Atom.size).sum

/-- Size of an instance: total size of the query and all examples. -/
def size (x : Instance) : ℕ :=
  x.query.size + (x.pos.map DataExample.size).sum + (x.neg.map DataExample.size).sum

/-! ### Data examples, homomorphisms, cores -/

/-- Apply a map (variable renaming / homomorphism) to an atom. -/
def Atom.map (h : ℕ → ℕ) (a : Atom) : Atom := ⟨a.rel, a.args.map h⟩

/-- The signature `(R, arity)` of an atom. -/
def Atom.sig (a : Atom) : ℕ × ℕ := (a.rel, a.args.length)

/-- A data example given by a finite set of facts and a tuple of distinguished
elements. -/
structure FinExample where
  facts : Finset Atom
  tuple : List ℕ

/-- The active domain of a set of facts. -/
def adom (I : Finset Atom) : Set ℕ := {v | ∃ f ∈ I, v ∈ f.args}

/-- `h` is a homomorphism `(I, a) → (J, b)`: it preserves all facts and maps `a`
to `b`. -/
def IsHom (e e' : FinExample) (h : ℕ → ℕ) : Prop :=
  (∀ f ∈ e.facts, f.map h ∈ e'.facts) ∧ e.tuple.map h = e'.tuple

/-- `e → e'`: there is a homomorphism from `e` to `e'`. -/
def HomTo (e e' : FinExample) : Prop := ∃ h : ℕ → ℕ, IsHom e e' h

/-- A data example `e` is a core if every homomorphism `e → e` is surjective
(onto the active domain). -/
def IsCoreExample (e : FinExample) : Prop :=
  ∀ h : ℕ → ℕ, IsHom e e h → ∀ v ∈ adom e.facts, ∃ u ∈ adom e.facts, h u = v

/-- `C` is (the fact set of) a core of the data example `e = (I, a)`: `C ⊆ I`,
`(C, a)` is a core, and `(I, a)` and `(C, a)` are homomorphically equivalent. -/
def IsCoreOf (e : FinExample) (C : Finset Atom) : Prop :=
  C ⊆ e.facts ∧ IsCoreExample ⟨C, e.tuple⟩ ∧
    HomTo e ⟨C, e.tuple⟩ ∧ HomTo ⟨C, e.tuple⟩ e

/-! ### Conjunctive queries -/

/-- The canonical example `e_q = (I_q, ⟨x₁, …, x_k⟩)` of a CQ. -/
def CQ.canonical (q : CQ) : FinExample := ⟨q.body.toFinset, q.head⟩

/-- A data example as a `FinExample`. -/
def DataExample.toFin (e : DataExample) : FinExample := ⟨e.facts.toFinset, e.tuple⟩

/-- `e ∈ [[q]]`, i.e. `a ∈ q(I)` for `e = (I, a)`: there is a homomorphism `e_q → e`. -/
def CQ.Answers (q : CQ) (e : DataExample) : Prop := HomTo q.canonical e.toFin

/-- Safety condition: each answer variable occurs in some body atom. -/
def CQ.Safe (q : CQ) : Prop := ∀ x ∈ q.head, ∃ α ∈ q.body, x ∈ α.args

/-- Query containment `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for every database instance `I`. -/
def CQ.Contained (q₁ q₂ : CQ) : Prop :=
  ∀ e : DataExample, q₁.Answers e → q₂.Answers e

/-- `q` fits `E = (E⁺, E⁻)`. -/
def Fits (q : CQ) (pos neg : List DataExample) : Prop :=
  (∀ e ∈ pos, q.Answers e) ∧ (∀ e ∈ neg, ¬ q.Answers e)

/-! ### Edit distance (Definition 5.4) -/

/-- `n` is the value `|core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|` for some choice of cores and
some bijective variable renaming `ρ` with `ρ(yᵢ) = xᵢ`. -/
def EditCost (q₁ q₂ : CQ) (n : ℕ) : Prop :=
  ∃ (C₁ C₂ : Finset Atom) (ρ : Equiv.Perm ℕ),
    IsCoreOf q₁.canonical C₁ ∧ IsCoreOf q₂.canonical C₂ ∧
    q₂.head.map ρ = q₁.head ∧
    (symmDiff C₁ (C₂.image (Atom.map ρ))).card = n

/-- `edit-dist(q₁, q₂)`: the minimum over bijective variable renamings `ρ` with
`ρ(yᵢ) = xᵢ` of `|core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|`. -/
noncomputable def editDist (q₁ q₂ : CQ) : ℕ := sInf {n | EditCost q₁ q₂ n}

/-! ### The problem -/

/-- The signatures `(R, arity)` of the relation symbols occurring in `(q, E)`. -/
def Instance.schema (x : Instance) : Set (ℕ × ℕ) :=
  {s | (∃ α ∈ x.query.body, α.sig = s) ∨
       (∃ e ∈ x.pos ++ x.neg, ∃ f ∈ e.facts, f.sig = s)}

/-- All atoms and facts of the instance. -/
def Instance.allAtoms (x : Instance) : List Atom :=
  x.query.body ++ (x.pos ++ x.neg).flatMap DataExample.facts

/-- Well-formedness of the input: `q` is a safe CQ whose answer variables are
pairwise distinct; every relation symbol is used with a single arity; all examples
have the same arity as `q`. -/
def Instance.WellFormed (x : Instance) : Prop :=
  x.query.Safe ∧ x.query.head.Nodup ∧
  (∀ α ∈ x.allAtoms, ∀ β ∈ x.allAtoms, α.rel = β.rel → α.args.length = β.args.length) ∧
  (∀ e ∈ x.pos ++ x.neg, e.tuple.length = x.query.head.length)

/-- The candidate queries for `x`: safe CQs of the same arity as `q`, with pairwise
distinct answer variables, using only relation symbols occurring in `(q, E)`. -/
def Instance.Candidate (x : Instance) (q' : CQ) : Prop :=
  q'.Safe ∧ q'.head.Nodup ∧ q'.head.length = x.query.head.length ∧
  ∀ α ∈ q'.body, α.sig ∈ x.schema

/-- Condition (i) of a generalization: `q'` fits `E` and `q ⊆ q'`. -/
def Instance.FitsAbove (x : Instance) (q' : CQ) : Prop :=
  Fits q' x.pos x.neg ∧ x.query.Contained q'

/-- `q'` is a ⪯^edit-dist-generalization for `(q, E)`: `q'` fits `E`, `q ⊆ q'`, and
there is no CQ `q''` with the same property and `edit-dist(q, q'') < edit-dist(q, q')`. -/
def Instance.IsGeneralization (x : Instance) (q' : CQ) : Prop :=
  x.Candidate q' ∧ x.FitsAbove q' ∧
  ¬ ∃ q'' : CQ, x.Candidate q'' ∧ x.FitsAbove q'' ∧
      editDist x.query q'' < editDist x.query q'

/-- Yes-instances: well-formed annotated CQs `(q, E)` for which a
⪯^edit-dist-generalization exists. -/
def IsYes (x : Instance) : Prop :=
  x.WellFormed ∧ ∃ q' : CQ, x.IsGeneralization q'

end Problem
