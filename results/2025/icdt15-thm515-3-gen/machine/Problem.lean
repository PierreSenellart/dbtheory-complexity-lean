import Mathlib

/-!
# `⪯^edit-dist`-generalization-verification

Formalization of the decision problem `⪯^edit-dist-generalization-verification` of
ten Cate, Kolaitis and Lutz, "Query Repairs" (ICDT 2025, Section 3 and Section 5.1):

* Input: an annotated CQ `(q, E)` with `E = (E⁺, E⁻)` and a CQ `q'`.
* Output: yes iff `q'` is a `⪯^edit-dist`-generalization for `(q, E)`.

Relation symbols, variables and database values are all natural numbers.
-/

namespace Problem

/-- An atom / fact `R(t₁, …, tₙ)`: a relation symbol (first component) together with
its argument list (second component).  In a query the arguments are variables, in a
database instance they are values. -/
abbrev Atom : Type := ℕ × List ℕ

/-- A conjunctive query `q(x₁, …, x_k) :- α₁, …, αₙ`: the sequence of answer variables
and the list of body atoms (no constants). -/
structure CQ where
  answer : List ℕ
  body : List Atom

/-- A data example `(I, a)`: a database instance `I` (a finite set of facts, given as a
list) and a tuple `a` of values. -/
structure DataExample where
  facts : List Atom
  tuple : List ℕ

/-- An input of `⪯^edit-dist`-generalization-verification: an annotated CQ `(q, E)`,
where `E = (E⁺, E⁻)` is a collection of labeled examples, together with a CQ `q'`. -/
structure Instance where
  /-- the input query `q` -/
  query : CQ
  /-- the positive examples `E⁺` -/
  pos : List DataExample
  /-- the negative examples `E⁻` -/
  neg : List DataExample
  /-- the query `q'` to be verified -/
  candidate : CQ

/-! ## Size -/

/-- Length of the binary representation of a natural number (`0` has length `1`). -/
def numSize (n : ℕ) : ℕ := max (Nat.size n) 1

/-- Size of a list of numbers: the sum of the binary lengths of its entries, plus one. -/
def listSize (l : List ℕ) : ℕ := 1 + (l.map numSize).sum

/-- Size of an atom: its relation symbol and its arguments, plus one. -/
def atomSize (α : Atom) : ℕ := 1 + numSize α.1 + listSize α.2

/-- Size of a CQ: its answer tuple and all its atoms. -/
def cqSize (q : CQ) : ℕ := listSize q.answer + (q.body.map atomSize).sum + 1

/-- Size of a data example: its tuple and all its facts. -/
def exampleSize (e : DataExample) : ℕ := listSize e.tuple + (e.facts.map atomSize).sum + 1

/-- Size of an instance: total size of `q`, of all examples, and of `q'`. -/
def size (x : Instance) : ℕ :=
  cqSize x.query + (x.pos.map exampleSize).sum + (x.neg.map exampleSize).sum +
    cqSize x.candidate

/-! ## Query semantics, homomorphisms, cores -/

/-- Apply a map to the arguments of an atom. -/
def renameAtom (h : ℕ → ℕ) (α : Atom) : Atom := (α.1, α.2.map h)

/-- `a ∈ q(I)`: there is an assignment `h` of values to the variables of `q` sending every
body atom of `q` to a fact of `I` and the answer variables to `a`. -/
def Answers (q : CQ) (I : Finset Atom) (a : List ℕ) : Prop :=
  ∃ h : ℕ → ℕ, (∀ α ∈ q.body, renameAtom h α ∈ I) ∧ q.answer.map h = a

/-- Query containment `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for every database instance `I`. -/
def Contained (q₁ q₂ : CQ) : Prop :=
  ∀ (I : Finset Atom) (a : List ℕ), Answers q₁ I a → Answers q₂ I a

/-- `q` fits `E = (E⁺, E⁻)`: `a ∈ q(I)` for each `(I, a) ∈ E⁺` and `a ∉ q(I)` for each
`(I, a) ∈ E⁻`. -/
def Fits (q : CQ) (pos neg : List DataExample) : Prop :=
  (∀ e ∈ pos, Answers q e.facts.toFinset e.tuple) ∧
  (∀ e ∈ neg, ¬ Answers q e.facts.toFinset e.tuple)

/-- `h` is a homomorphism of data examples `(I, a) → (J, b)`: it maps every fact of `I`
to a fact of `J`, and `a` to `b`. -/
def IsHom (h : ℕ → ℕ) (I : Finset Atom) (a : List ℕ) (J : Finset Atom) (b : List ℕ) : Prop :=
  (∀ α ∈ I, renameAtom h α ∈ J) ∧ a.map h = b

/-- The active domain of a set of facts. -/
def adom (I : Finset Atom) : Set ℕ := {v | ∃ α ∈ I, v ∈ α.2}

/-- The data example `(I, a)` is a core: every homomorphism `(I, a) → (I, a)` is
surjective (onto `adom I`). -/
def IsCoreExample (I : Finset Atom) (a : List ℕ) : Prop :=
  ∀ h : ℕ → ℕ, IsHom h I a I a → ∀ v ∈ adom I, ∃ u ∈ adom I, h u = v

/-- The canonical instance `I_q` of a CQ `q` (its body atoms as facts). -/
def canonicalFacts (q : CQ) : Finset Atom := q.body.toFinset

/-- `C` is a core of the canonical example `e_q = (I_q, x)`: `C ⊆ I_q`, `(C, x)` is a core,
and `(C, x)` and `(I_q, x)` are homomorphically equivalent. -/
def IsCoreOf (q : CQ) (C : Finset Atom) : Prop :=
  C ⊆ canonicalFacts q ∧ IsCoreExample C q.answer ∧
  (∃ h, IsHom h (canonicalFacts q) q.answer C q.answer) ∧
  (∃ h, IsHom h C q.answer (canonicalFacts q) q.answer)

/-- The values `|core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|`, for `ρ` a bijective variable renaming
with `ρ(yᵢ) = xᵢ` (where `x`, `y` are the answer variables of `q₁`, `q₂`). -/
def editDistValues (q₁ q₂ : CQ) : Set ℕ :=
  {n | ∃ (C₁ C₂ : Finset Atom) (ρ : Equiv.Perm ℕ),
    IsCoreOf q₁ C₁ ∧ IsCoreOf q₂ C₂ ∧ q₂.answer.map ρ = q₁.answer ∧
    (symmDiff C₁ (C₂.image (renameAtom ρ))).card = n}

/-- Edit distance of CQs (Definition 5.4):
`edit-dist(q₁, q₂) = min_ρ |core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|`. -/
noncomputable def editDist (q₁ q₂ : CQ) : ℕ := sInf (editDistValues q₁ q₂)

/-- The proximity pre-order `⪯^edit-dist` (Definition 5.2):
`q₁ ⪯_q q₂` iff `edit-dist(q, q₁) ≤ edit-dist(q, q₂)`. -/
def ProxLe (q q₁ q₂ : CQ) : Prop := editDist q q₁ ≤ editDist q q₂

/-- Strict version: `q₁ ≺_q q₂` iff `q₁ ⪯_q q₂` and not `q₂ ⪯_q q₁`. -/
def ProxLt (q q₁ q₂ : CQ) : Prop := ProxLe q q₁ q₂ ∧ ¬ ProxLe q q₂ q₁

/-! ## The query language and the problem -/

/-- All atoms occurring in the annotated CQ `(q, E)`. -/
def annotatedAtoms (x : Instance) : List Atom :=
  x.query.body ++ (x.pos.map DataExample.facts).flatten ++
    (x.neg.map DataExample.facts).flatten

/-- The schema of `(q, E)`: the relation symbols occurring in `(q, E)`, each with its arity. -/
def schema (x : Instance) : List (ℕ × ℕ) :=
  (annotatedAtoms x).map fun α => (α.1, α.2.length)

/-- `p` is a CQ of the query language considered in Section 5.1, of arity `k`, over the
schema `S`: it has `k` answer variables, which are pairwise distinct, every answer variable
occurs in some body atom (safety), and every body atom uses a relation symbol of `S`
with its arity. -/
def IsCQ (S : List (ℕ × ℕ)) (k : ℕ) (p : CQ) : Prop :=
  p.answer.length = k ∧ p.answer.Nodup ∧ (∀ v ∈ p.answer, ∃ α ∈ p.body, v ∈ α.2) ∧
  ∀ α ∈ p.body, (α.1, α.2.length) ∈ S

/-- The CQs ranged over for the annotated CQ `(q, E)` of the input: CQs of the arity of `q`
using only relation symbols of `(q, E)` (Remark 3.1). -/
def InLanguage (x : Instance) (p : CQ) : Prop :=
  IsCQ (schema x) x.query.answer.length p

/-- Well-formedness of the annotated CQ `(q, E)`: `q` is a CQ of the language, every
relation symbol is used with a single arity, and every example has the arity of `q`. -/
def WellFormed (x : Instance) : Prop :=
  InLanguage x x.query ∧
  (∀ α ∈ annotatedAtoms x, ∀ β ∈ annotatedAtoms x, α.1 = β.1 → α.2.length = β.2.length) ∧
  (∀ e ∈ x.pos ++ x.neg, e.tuple.length = x.query.answer.length)

/-- Condition (i) of a generalization: `p` fits `E` and `q ⊆ p`. -/
def GenCandidate (x : Instance) (p : CQ) : Prop :=
  Fits p x.pos x.neg ∧ Contained x.query p

/-- `p` is a `⪯^edit-dist`-generalization for `(q, E)`: (i) `p` fits `E` and `q ⊆ p`, and
(ii) there is no CQ `p''` with `p'' ≺_q p` that satisfies (i). -/
def IsEditDistGeneralization (x : Instance) (p : CQ) : Prop :=
  InLanguage x p ∧ GenCandidate x p ∧
  ¬ ∃ p'' : CQ, InLanguage x p'' ∧ GenCandidate x p'' ∧ ProxLt x.query p'' p

/-- Yes-instances of `⪯^edit-dist`-generalization-verification: the input is well formed
and `q'` is a `⪯^edit-dist`-generalization for `(q, E)`. -/
def IsYes (x : Instance) : Prop :=
  WellFormed x ∧ IsEditDistGeneralization x x.candidate

end Problem
