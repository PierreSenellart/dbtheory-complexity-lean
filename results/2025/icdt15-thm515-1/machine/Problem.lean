import Mathlib

/-!
# edit-dist-bounded-fitting-existence

Decision problem of Theorem 5.15(1) of "Query Repairs" (ten Cate, Kolaitis, Lutz, ICDT 2025)
(Theorem 5.16 in the full version): given an annotated CQ `(q, E)` and a distance bound `d`
(written in unary), is there a CQ `q'` that fits `E` with `edit-dist(q, q') ≤ d`?

Relation symbols, variables and values are natural numbers. A schema is a list of arities:
relation symbol `R` belongs to the schema `S` iff `R < S.length`, and its arity is `S[R]`.
-/

namespace Problem

/-- An atom / fact `R(a₁, …, aₙ)`: a relation symbol together with its argument tuple. -/
abbrev Atom := ℕ × List ℕ

/-- A conjunctive query `q(x₁, …, xₖ) :- α₁, …, αₙ` (no constants): the sequence of answer
variables and the list of body atoms. -/
structure CQ where
  answer : List ℕ
  body : List Atom
  deriving DecidableEq

/-- A data example `(I, a)`: a database instance (a finite set of facts, given as a list) and a
tuple of values. -/
structure DataExample where
  facts : List Atom
  tuple : List ℕ
  deriving DecidableEq

/-- An instance of edit-dist-bounded-fitting-existence: a schema (list of arities), an
annotated CQ `(q, E)` with `E = (E⁺, E⁻)`, and a distance bound `d`. -/
structure Instance where
  schema : List ℕ
  query : CQ
  pos : List DataExample
  neg : List DataExample
  bound : ℕ
  deriving DecidableEq

/-! ### Well-formedness -/

/-- An atom is over the schema `S`: its relation symbol is in `S` and the number of arguments
equals the arity of the symbol. -/
def AtomOver (S : List ℕ) (f : Atom) : Prop :=
  ∃ h : f.1 < S.length, f.2.length = S[f.1]

/-- A CQ over `S` in the sense of Section 5: all atoms are over `S`, every answer variable occurs
in some atom (safety condition), and the sequence of answer variables is repetition-free. -/
def CQ.WellFormed (S : List ℕ) (q : CQ) : Prop :=
  (∀ f ∈ q.body, AtomOver S f) ∧
  (∀ x ∈ q.answer, ∃ f ∈ q.body, x ∈ f.2) ∧
  q.answer.Nodup

/-- A data example over `S` of arity `k`. -/
def DataExample.WellFormed (S : List ℕ) (k : ℕ) (e : DataExample) : Prop :=
  (∀ f ∈ e.facts, AtomOver S f) ∧ e.tuple.length = k

/-! ### Instances, homomorphisms, cores -/

/-- Active domain of a set of facts. -/
def adom (I : Finset Atom) : Finset ℕ := I.biUnion fun f => f.2.toFinset

/-- Image of a set of facts under a map on values / variables. -/
def mapFacts (h : ℕ → ℕ) (I : Finset Atom) : Finset Atom :=
  I.image fun f => (f.1, f.2.map h)

/-- `h` is a homomorphism from the data example `(I, a)` to the data example `(J, b)`:
it preserves all facts and maps `a` to `b` componentwise. -/
def IsHom (I : Finset Atom) (a : List ℕ) (J : Finset Atom) (b : List ℕ) (h : ℕ → ℕ) : Prop :=
  (∀ f ∈ I, (f.1, f.2.map h) ∈ J) ∧ a.map h = b

/-- `(I, a) → (J, b)`: some homomorphism exists. -/
def HomTo (I : Finset Atom) (a : List ℕ) (J : Finset Atom) (b : List ℕ) : Prop :=
  ∃ h : ℕ → ℕ, IsHom I a J b h

/-- `(I, a)` is a core: every homomorphism `(I, a) → (I, a)` is surjective (onto `adom I`). -/
def IsCore (I : Finset Atom) (a : List ℕ) : Prop :=
  ∀ h : ℕ → ℕ, IsHom I a I a h → ∀ v ∈ adom I, ∃ u ∈ adom I, h u = v

/-- `(C, a)` is a core of `(I, a)`: `C ⊆ I`, `(C, a)` is a core, and `(C, a)`, `(I, a)` are
homomorphically equivalent. -/
def IsCoreOf (C I : Finset Atom) (a : List ℕ) : Prop :=
  C ⊆ I ∧ IsCore C a ∧ HomTo I a C a ∧ HomTo C a I a

/-- The fact set `I_q` of the canonical example `e_q = (I_q, ⟨x₁, …, xₖ⟩)` of a CQ. -/
def CQ.canon (q : CQ) : Finset Atom := q.body.toFinset

/-! ### Edit distance (Definition 5.4) -/

/-- `edit-dist(q₁, q₂)` for `q₁(x₁,…,xₖ)` and `q₂(y₁,…,yₖ)`: the minimum, over bijective
variable renamings `ρ` with `ρ(yᵢ) = xᵢ`, of `|core(e_{q₁}) ⊕ ρ(core(e_{q₂}))|`. Cores are
unique up to isomorphism fixing the answer tuple, so the cores are taken to be any cores. -/
noncomputable def editDist (q₁ q₂ : CQ) : ℕ :=
  sInf {n | ∃ (C₁ C₂ : Finset Atom) (ρ : Equiv.Perm ℕ),
    IsCoreOf C₁ q₁.canon q₁.answer ∧ IsCoreOf C₂ q₂.canon q₂.answer ∧
    q₂.answer.map ρ = q₁.answer ∧
    (symmDiff C₁ (mapFacts ρ C₂)).card = n}

/-! ### Fitting -/

/-- `q` fits `E = (E⁺, E⁻)`: `e_q → e` for each `e ∈ E⁺` and `e_q ↛ e` for each `e ∈ E⁻`. -/
def Fits (q : CQ) (pos neg : List DataExample) : Prop :=
  (∀ e ∈ pos, HomTo q.canon q.answer e.facts.toFinset e.tuple) ∧
  (∀ e ∈ neg, ¬ HomTo q.canon q.answer e.facts.toFinset e.tuple)

/-- Relation symbols occurring in the annotated CQ `(q, E)` (Remark 3.1). -/
def Instance.symbols (x : Instance) : Set ℕ :=
  {R | (∃ f ∈ x.query.body, f.1 = R) ∨
       (∃ e ∈ x.pos ++ x.neg, ∃ f ∈ e.facts, f.1 = R)}

/-- The input is well formed: `q` is a CQ over the schema (safe, repetition-free answer
variables) and all examples are over the schema and have the arity of `q`. -/
def Instance.WellFormed (x : Instance) : Prop :=
  x.query.WellFormed x.schema ∧
  ∀ e ∈ x.pos ++ x.neg, e.WellFormed x.schema x.query.answer.length

/-- Yes-instances: the input is well formed and there is a CQ `q'` of the arity of `q`, over the
schema and using only relation symbols occurring in `(q, E)`, that fits `E` and satisfies
`edit-dist(q, q') ≤ d`. -/
def IsYes (x : Instance) : Prop :=
  x.WellFormed ∧
  ∃ q' : CQ,
    q'.WellFormed x.schema ∧
    q'.answer.length = x.query.answer.length ∧
    (∀ f ∈ q'.body, f.1 ∈ x.symbols) ∧
    Fits q' x.pos x.neg ∧
    editDist x.query q' ≤ x.bound

/-! ### Size -/

/-- Length of the binary representation of a natural number. -/
def bits (n : ℕ) : ℕ := max (Nat.size n) 1

/-- Size of a list of numbers written in binary (one separator per entry). -/
def listSize (l : List ℕ) : ℕ := (l.map fun n => bits n + 1).sum + 1

/-- Size of an atom: its relation symbol and its arguments. -/
def atomSize (f : Atom) : ℕ := bits f.1 + listSize f.2

def cqSize (q : CQ) : ℕ := listSize q.answer + (q.body.map atomSize).sum + 1

def exampleSize (e : DataExample) : ℕ := (e.facts.map atomSize).sum + listSize e.tuple + 1

/-- Size of an instance: the schema, the CQ and the examples with all numbers in binary,
and the distance bound `d` in unary (`d + 1` symbols). -/
def size (x : Instance) : ℕ :=
  listSize x.schema + cqSize x.query + (x.pos.map exampleSize).sum +
    (x.neg.map exampleSize).sum + (x.bound + 1)

end Problem
