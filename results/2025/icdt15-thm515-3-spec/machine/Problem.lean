import Mathlib

/-!
# ⪯^edit-dist-specialization-verification

Input: an annotated CQ `(q, E)` with `E = (E⁺, E⁻)` and a CQ `q'`.
Output: yes iff `q'` is a ⪯^edit-dist-specialization for `(q, E)`.

Relation names, variables and values are natural numbers.  A relation symbol is
determined by its name together with its arity (the length of the argument list).
-/

namespace Problem

/-- An atom `R(u₁, …, uₙ)` (of a CQ body, arguments are variables) or a fact
`R(a₁, …, aₙ)` (of a database instance, arguments are values). -/
structure Atom where
  rel : ℕ
  args : List ℕ
  deriving DecidableEq, Repr

/-- The relation symbol of an atom: its name together with its arity. -/
def Atom.sig (f : Atom) : ℕ × ℕ := (f.rel, f.args.length)

/-- Apply a map to all arguments of an atom. -/
def Atom.map (h : ℕ → ℕ) (f : Atom) : Atom := ⟨f.rel, f.args.map h⟩

/-- A conjunctive query `q(x₁, …, xₖ) :- α₁, …, αₙ`: `head` is the tuple of answer
variables, `body` the list of atoms. -/
structure CQ where
  head : List ℕ
  body : List Atom
  deriving DecidableEq, Repr

/-- A data example `(I, a)`: a database instance `I` (a finite set of facts, given as
a list) together with a tuple `a` of values. -/
structure DataExample where
  facts : List Atom
  tuple : List ℕ
  deriving DecidableEq, Repr

/-- An input of ⪯^edit-dist-specialization-verification: the annotated CQ
`(query, (pos, neg))` and the candidate CQ `candidate`. -/
structure Instance where
  query : CQ
  pos : List DataExample
  neg : List DataExample
  candidate : CQ
  deriving DecidableEq, Repr

/-! ### Size -/

/-- Length of the binary representation of a natural number. -/
def bitLen (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of a list of numbers: one unit per entry plus the binary length of each entry. -/
def numsSize (l : List ℕ) : ℕ := (l.map fun n => bitLen n + 1).sum

def Atom.size (f : Atom) : ℕ := 1 + bitLen f.rel + numsSize f.args

def atomsSize (l : List Atom) : ℕ := (l.map Atom.size).sum

def CQ.size (q : CQ) : ℕ := numsSize q.head + atomsSize q.body

def DataExample.size (e : DataExample) : ℕ := 1 + atomsSize e.facts + numsSize e.tuple

/-- Size of an instance: total binary encoding length of the query, the examples and
the candidate query. -/
def size (x : Instance) : ℕ :=
  1 + x.query.size + (x.pos.map DataExample.size).sum + (x.neg.map DataExample.size).sum
    + x.candidate.size

/-! ### Conjunctive queries: well-formedness, semantics, containment -/

/-- Safety condition: every answer variable occurs in some atom of the body. -/
def CQ.Safe (q : CQ) : Prop := ∀ x ∈ q.head, ∃ f ∈ q.body, x ∈ f.args

/-- The sequence of answer variables is repetition-free (Section 5 restriction). -/
def CQ.HeadNodup (q : CQ) : Prop := q.head.Nodup

/-- `a ∈ q(I)`: there is an assignment `h` of values to the variables sending every atom
of the body to a fact of `I` and the answer variables to `a`. -/
def CQ.Answers (q : CQ) (I : Finset Atom) (a : List ℕ) : Prop :=
  ∃ h : ℕ → ℕ, (∀ f ∈ q.body, f.map h ∈ I) ∧ q.head.map h = a

/-- `(I, a) ∈ [[q]]` for a data example. -/
def CQ.Accepts (q : CQ) (e : DataExample) : Prop := q.Answers e.facts.toFinset e.tuple

/-- Query containment `q₁ ⊆ q₂`: `q₁(I) ⊆ q₂(I)` for every database instance `I`. -/
def CQ.ContainedIn (q₁ q₂ : CQ) : Prop :=
  ∀ (I : Finset Atom) (a : List ℕ), q₁.Answers I a → q₂.Answers I a

/-- `q` fits `E = (E⁺, E⁻)`. -/
def CQ.Fits (q : CQ) (pos neg : List DataExample) : Prop :=
  (∀ e ∈ pos, q.Accepts e) ∧ (∀ e ∈ neg, ¬ q.Accepts e)

/-! ### Homomorphisms and cores of examples -/

/-- `h` is a homomorphism from `(I, a)` to `(J, b)`. -/
def IsHom (h : ℕ → ℕ) (I : Finset Atom) (a : List ℕ) (J : Finset Atom) (b : List ℕ) : Prop :=
  (∀ f ∈ I, f.map h ∈ J) ∧ a.map h = b

/-- Active domain of a finite set of facts. -/
def adom (I : Finset Atom) : Set ℕ := {v | ∃ f ∈ I, v ∈ f.args}

/-- `(I, a)` is a core: every homomorphism `(I, a) → (I, a)` is surjective on `adom I`. -/
def IsCore (I : Finset Atom) (a : List ℕ) : Prop :=
  ∀ h : ℕ → ℕ, IsHom h I a I a → ∀ v ∈ adom I, ∃ u ∈ adom I, h u = v

/-- `(C, a)` is a core of `(I, a)`: `C ⊆ I`, `(C, a)` is a core, and `(I, a)` and
`(C, a)` are homomorphically equivalent. -/
def IsCoreOf (C I : Finset Atom) (a : List ℕ) : Prop :=
  C ⊆ I ∧ IsCore C a ∧ (∃ h, IsHom h I a C a) ∧ (∃ h, IsHom h C a I a)

/-- The facts of the canonical example `e_q = (I_q, head)` of a CQ. -/
def CQ.canonFacts (q : CQ) : Finset Atom := q.body.toFinset

/-! ### Edit distance and the proximity pre-order ⪯^edit-dist -/

/-- Symmetric difference of two finite sets of facts. -/
def symmDiffAtoms (A B : Finset Atom) : Finset Atom := (A \ B) ∪ (B \ A)

/-- The values `|core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|` for cores `C₁` of `e_{q₁}`, `C₂` of
`e_{q₂}` and bijective variable renamings `ρ` with `ρ(yᵢ) = xᵢ`. -/
def editDistValues (q₁ q₂ : CQ) : Set ℕ :=
  {n | ∃ (C₁ C₂ : Finset Atom) (ρ : Equiv.Perm ℕ),
      IsCoreOf C₁ q₁.canonFacts q₁.head ∧ IsCoreOf C₂ q₂.canonFacts q₂.head ∧
      q₂.head.map ρ = q₁.head ∧
      n = (symmDiffAtoms C₁ (C₂.image (Atom.map ρ))).card}

/-- Definition 5.4: `edit-dist(q₁, q₂)`, the minimum of `editDistValues q₁ q₂`. -/
noncomputable def editDist (q₁ q₂ : CQ) : ℕ := sInf (editDistValues q₁ q₂)

/-- Definition 5.2 for `edit-dist`: `q₁ ⪯_q q₂` iff `edit-dist(q, q₁) ≤ edit-dist(q, q₂)`. -/
def EditPreceq (q q₁ q₂ : CQ) : Prop := editDist q q₁ ≤ editDist q q₂

/-- Strict part: `q₁ ≺_q q₂` iff `q₁ ⪯_q q₂` and not `q₂ ⪯_q q₁`. -/
def EditPrec (q q₁ q₂ : CQ) : Prop := EditPreceq q q₁ q₂ ∧ ¬ EditPreceq q q₂ q₁

/-! ### Specializations -/

/-- The schema `S` of an annotated CQ: the relation symbols (name and arity) occurring
in `q` or in the examples. -/
def schema (q : CQ) (pos neg : List DataExample) : List (ℕ × ℕ) :=
  q.body.map Atom.sig ++ (pos ++ neg).flatMap (fun e => e.facts.map Atom.sig)

/-- The query language `L` for the annotated CQ: CQs of arity `k` with repetition-free
answer variables, satisfying the safety condition, and using only relation symbols
from `S` (Remark 3.1). -/
def InLanguage (S : List (ℕ × ℕ)) (k : ℕ) (q : CQ) : Prop :=
  q.head.length = k ∧ q.HeadNodup ∧ q.Safe ∧ ∀ f ∈ q.body, f.sig ∈ S

/-- Condition (i) of a ⪯-specialization for `(q, E)`, for queries of `L`:
`q'` fits `E` and `q' ⊆ q`. -/
def SpecCandidate (q : CQ) (pos neg : List DataExample) (q' : CQ) : Prop :=
  InLanguage (schema q pos neg) q.head.length q' ∧ q'.Fits pos neg ∧ q'.ContainedIn q

/-- `q'` is a ⪯^edit-dist-specialization for `(q, E)`: it satisfies (i), and no `q''`
satisfying (i) has `q'' ≺_q q'`. -/
def IsEditDistSpecialization (q : CQ) (pos neg : List DataExample) (q' : CQ) : Prop :=
  SpecCandidate q pos neg q' ∧
    ¬ ∃ q'' : CQ, SpecCandidate q pos neg q'' ∧ EditPrec q q'' q'

/-! ### Well-formedness of inputs and yes-instances -/

/-- All atoms and facts occurring in an input. -/
def allAtoms (x : Instance) : List Atom :=
  x.query.body ++ x.candidate.body ++ (x.pos ++ x.neg).flatMap DataExample.facts

/-- Well-formed input: `q` and `q'` are CQs (safe) with repetition-free answer variables,
`q'` and all examples have the arity of `q`, and every relation name is used with a
single arity throughout the input. -/
def WellFormed (x : Instance) : Prop :=
  x.query.Safe ∧ x.query.HeadNodup ∧ x.candidate.Safe ∧ x.candidate.HeadNodup ∧
  x.candidate.head.length = x.query.head.length ∧
  (∀ e ∈ x.pos ++ x.neg, e.tuple.length = x.query.head.length) ∧
  (∀ f ∈ allAtoms x, ∀ g ∈ allAtoms x, f.rel = g.rel → f.args.length = g.args.length)

/-- Yes-instances: well-formed inputs whose candidate CQ is a ⪯^edit-dist-specialization
for the annotated CQ. -/
def IsYes (x : Instance) : Prop :=
  WellFormed x ∧ IsEditDistSpecialization x.query x.pos x.neg x.candidate

end Problem
