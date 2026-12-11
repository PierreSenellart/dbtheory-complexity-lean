import Mathlib

/-!
# ⪯^edit-dist-repair-existence

Input: an annotated CQ `(q, E)`, i.e. a conjunctive query `q` together with a
collection `E = (E⁺, E⁻)` of labeled data examples.
Output: yes iff there is a ⪯^edit-dist-repair for `(q, E)`.

(ten Cate, Kolaitis, Lutz, "Query Repairs": Sections 2, 3, 5.1; problem
`⪯-Repair-Existence` of Section 3 instantiated with the proximity pre-order
`⪯^edit-dist` induced by `edit-dist` of Definition 5.4 via Definition 5.2.)
-/

namespace Problem

/-- A relational atom (or fact) `R(a₁, …, aₙ)`: relation symbols, variables and
values are all encoded by natural numbers. -/
structure Atom where
  rel : ℕ
  args : List ℕ
deriving DecidableEq

/-- A conjunctive query `q(x₁, …, x_k) :- α₁, …, αₙ`: `head` is the sequence of
answer variables, `body` the list of atoms (no constants). -/
structure CQ where
  head : List ℕ
  body : List Atom

/-- A data example `(I, a)`: a database instance `I` (finite set of facts, given
as a list) together with a tuple `a` of values. -/
structure DataExample where
  facts : List Atom
  tuple : List ℕ

/-- An annotated CQ `(q, E)` with `E = (E⁺, E⁻)`. -/
structure Instance where
  query : CQ
  pos : List DataExample
  neg : List DataExample

/-! ### Size -/

/-- Length of the binary representation of a natural number. -/
def bits (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of an atom: its relation symbol and its arguments, in binary. -/
def Atom.size (a : Atom) : ℕ := bits a.rel + (a.args.map bits).sum

def CQ.size (q : CQ) : ℕ :=
  1 + (q.head.map bits).sum + (q.body.map Atom.size).sum

def DataExample.size (e : DataExample) : ℕ :=
  1 + (e.facts.map Atom.size).sum + (e.tuple.map bits).sum

/-- Size of an instance: total binary length of all symbols of the query and of
all examples. -/
def size (inst : Instance) : ℕ :=
  1 + inst.query.size + (inst.pos.map DataExample.size).sum
    + (inst.neg.map DataExample.size).sum

/-! ### Query evaluation and fitting (Section 2) -/

/-- Apply a map to the arguments of an atom. -/
def Atom.map (h : ℕ → ℕ) (a : Atom) : Atom := ⟨a.rel, a.args.map h⟩

/-- `a ∈ q(I)`: some assignment of the variables of `q` sends every atom of the
body to a fact of `I` and the answer variables to `a`. -/
def CQ.Answers (q : CQ) (I : List Atom) (a : List ℕ) : Prop :=
  ∃ h : ℕ → ℕ, (∀ α ∈ q.body, α.map h ∈ I) ∧ q.head.map h = a

/-- `q` fits `E = (E⁺, E⁻)`: `a ∈ q(I)` for every `(I, a) ∈ E⁺` and
`a ∉ q(I)` for every `(I, a) ∈ E⁻`. -/
def CQ.Fits (q : CQ) (inst : Instance) : Prop :=
  (∀ e ∈ inst.pos, q.Answers e.facts e.tuple) ∧
  (∀ e ∈ inst.neg, ¬ q.Answers e.facts e.tuple)

/-! ### Homomorphisms and cores (Section 2) -/

/-- `h` is a homomorphism from the example `(I, a)` to the example `(J, b)`:
it maps every fact of `I` to a fact of `J`, and `a` to `b`. -/
def IsHom (h : ℕ → ℕ) (I : Finset Atom) (a : List ℕ) (J : Finset Atom) (b : List ℕ) :
    Prop :=
  (∀ f ∈ I, f.map h ∈ J) ∧ a.map h = b

/-- `(I, a) → (J, b)`. -/
def HomTo (I : Finset Atom) (a : List ℕ) (J : Finset Atom) (b : List ℕ) : Prop :=
  ∃ h : ℕ → ℕ, IsHom h I a J b

/-- Active domain of an instance. -/
def adom (I : Finset Atom) : Set ℕ := {v | ∃ f ∈ I, v ∈ f.args}

/-- `(I, a)` is a core: every homomorphism `(I, a) → (I, a)` is surjective
(onto the active domain of `I`). -/
def IsCore (I : Finset Atom) (a : List ℕ) : Prop :=
  ∀ h : ℕ → ℕ, IsHom h I a I a → ∀ v ∈ adom I, ∃ u ∈ adom I, h u = v

/-- `(C, a)` is a core of `(I, a)`: `C` is a subinstance of `I`, `(C, a)` is a
core, and `(C, a)` and `(I, a)` are homomorphically equivalent. -/
def IsCoreOf (C I : Finset Atom) (a : List ℕ) : Prop :=
  C ⊆ I ∧ IsCore C a ∧ HomTo I a C a ∧ HomTo C a I a

/-- The database instance `I_q` of the canonical example `e_q = (I_q, ⟨x⟩)`. -/
def CQ.canon (q : CQ) : Finset Atom := q.body.toFinset

/-! ### Edit distance (Definition 5.4) and the induced pre-order (Definition 5.2) -/

/-- `edit-dist(q₁, q₂) ≤ n`: for a core `C₁` of `e_{q₁}`, a core `C₂` of `e_{q₂}`
and a bijective variable renaming `ρ` with `ρ(yᵢ) = xᵢ` (where `x`, `y` are the
answer variables of `q₁`, `q₂`), `|C₁ ⊕ ρ(C₂)| ≤ n`. -/
def EditDistLE (q₁ q₂ : CQ) (n : ℕ) : Prop :=
  ∃ C₁ C₂ : Finset Atom, ∃ ρ : Equiv.Perm ℕ,
    IsCoreOf C₁ q₁.canon q₁.head ∧ IsCoreOf C₂ q₂.canon q₂.head ∧
    q₂.head.map ρ = q₁.head ∧
    ((C₁ \ C₂.image (Atom.map ρ)) ∪ (C₂.image (Atom.map ρ) \ C₁)).card ≤ n

/-- `q₁ ⪯^edit-dist_q q₂`, i.e. `edit-dist(q, q₁) ≤ edit-dist(q, q₂)`. -/
def ProxLE (q q₁ q₂ : CQ) : Prop :=
  ∀ n : ℕ, EditDistLE q q₂ n → EditDistLE q q₁ n

/-- `q₁ ≺^edit-dist_q q₂`: `q₁ ⪯_q q₂` and not `q₂ ⪯_q q₁`. -/
def StrictlyCloser (q q₁ q₂ : CQ) : Prop :=
  ProxLE q q₁ q₂ ∧ ¬ ProxLE q q₂ q₁

/-! ### Repairs (Section 3, Remark 3.1, Section 5.1) -/

/-- All atoms of the annotated CQ: the body of `q` and the facts of all examples. -/
def Instance.atoms (inst : Instance) : List Atom :=
  inst.query.body ++ (inst.pos ++ inst.neg).flatMap DataExample.facts

/-- The relation symbol `R` occurs in `(q, E)` with arity `n`. -/
def Instance.HasSymbol (inst : Instance) (R n : ℕ) : Prop :=
  ∃ α ∈ inst.atoms, α.rel = R ∧ α.args.length = n

/-- `q'` belongs to the query language: a CQ of the same arity as `q` whose
answer variables are repetition-free, which is safe (every answer variable
occurs in an atom), and which uses only relation symbols occurring in `(q, E)`,
with their arities. -/
def Instance.IsCandidate (inst : Instance) (q' : CQ) : Prop :=
  q'.head.length = inst.query.head.length ∧
  q'.head.Nodup ∧
  (∀ x ∈ q'.head, ∃ α ∈ q'.body, x ∈ α.args) ∧
  (∀ α ∈ q'.body, inst.HasSymbol α.rel α.args.length)

/-- `q'` is a ⪯^edit-dist-repair for `(q, E)`: `q'` fits `E`, and no candidate
query that fits `E` is strictly closer to `q`. -/
def Instance.IsRepair (inst : Instance) (q' : CQ) : Prop :=
  inst.IsCandidate q' ∧ q'.Fits inst ∧
  ¬ ∃ q'' : CQ, inst.IsCandidate q'' ∧ q''.Fits inst ∧
      StrictlyCloser inst.query q'' q'

/-- Well-formedness of the input: every relation symbol is used with a single
arity throughout `(q, E)`; `q` is a safe CQ with repetition-free answer
variables; every example has the arity of `q`. -/
def Instance.WellFormed (inst : Instance) : Prop :=
  (∀ α ∈ inst.atoms, ∀ β ∈ inst.atoms, α.rel = β.rel → α.args.length = β.args.length) ∧
  inst.IsCandidate inst.query ∧
  (∀ e ∈ inst.pos ++ inst.neg, e.tuple.length = inst.query.head.length)

/-- Yes-instances of ⪯^edit-dist-repair-existence: well-formed annotated CQs
`(q, E)` for which a ⪯^edit-dist-repair exists. -/
def IsYes (inst : Instance) : Prop :=
  inst.WellFormed ∧ ∃ q' : CQ, inst.IsRepair q'

end Problem
