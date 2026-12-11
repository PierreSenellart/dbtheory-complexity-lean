import Mathlib

/-!
# WhyMultiplicity_NR[Q] for a fixed linear Datalog query Q

Formalization of the family of decision problems `WhyMultiplicity_NR[Q]`, one for
each linear Datalog query `Q = (Σ, R)` (class `LDat`), from
"Below and Above Why-Provenance for Datalog Queries" (Calautti, Livshits, Pieris,
Schneider, PODS 2024), Sections 2–3 (Theorem 3.6, item 3).

Constants, variables and predicate names are all encoded by natural numbers
(constants and variables live in separate fields, so the two sets are disjoint).
-/

namespace Problem

/-! ## Syntax -/

/-- A (constant-free) relational atom `R(x̄)` occurring in a rule: a predicate name and
a tuple of variables. -/
structure Atom where
  pred : ℕ
  args : List ℕ
  deriving DecidableEq

/-- A fact `R(c̄)`: a predicate name and a tuple of constants. -/
structure Fact where
  pred : ℕ
  args : List ℕ
  deriving DecidableEq

/-- A Datalog rule `R₀(x̄₀) :– R₁(x̄₁), …, Rₙ(x̄ₙ)`; the body is the sequence of its atoms. -/
structure Rule where
  head : Atom
  body : List Atom
  deriving DecidableEq

/-- Syntactic conditions on a rule: `n ≥ 1`, and every variable of the head occurs in
some body atom. -/
def Rule.WellFormed (σ : Rule) : Prop :=
  σ.body ≠ [] ∧ ∀ x ∈ σ.head.args, ∃ a ∈ σ.body, x ∈ a.args

/-- `p ∈ idb(Σ)`: some rule of `Σ` has `p` in its head. -/
def IsIntensional (prog : List Rule) (p : ℕ) : Prop :=
  ∃ σ ∈ prog, σ.head.pred = p

/-- Boolean version of `IsIntensional`. -/
def isIntensionalB (prog : List Rule) (p : ℕ) : Bool :=
  prog.any (fun σ => σ.head.pred == p)

/-- `p ∈ sch(Σ)`: `p` occurs in some rule of `Σ`. -/
def OccursIn (prog : List Rule) (p : ℕ) : Prop :=
  ∃ σ ∈ prog, ∃ a ∈ σ.head :: σ.body, a.pred = p

/-- `p ∈ edb(Σ)`: `p` occurs in `Σ` but in no rule head. -/
def IsExtensional (prog : List Rule) (p : ℕ) : Prop :=
  OccursIn prog p ∧ ¬ IsIntensional prog p

/-- A program is linear: each rule body has at most one atom (counted with its
position in the body) whose predicate is intensional. -/
def IsLinear (prog : List Rule) : Prop :=
  ∀ σ ∈ prog, (σ.body.filter (fun a => isIntensionalB prog a.pred)).length ≤ 1

/-- The fixed part of the input: a linear Datalog query `Q = (Σ, R)`.
`ar` gives the arity of each predicate of the schema; `answer` is the predicate `R`,
which must be intensional. -/
structure Param where
  /-- The Datalog program `Σ` (a finite set of rules, given as a list). -/
  program : List Rule
  /-- Arity of the predicates of the underlying schema. -/
  ar : ℕ → ℕ
  /-- The answer predicate `R`. -/
  answer : ℕ
  rules_wellFormed : ∀ σ ∈ program, σ.WellFormed
  arity_consistent : ∀ σ ∈ program, ∀ a ∈ σ.head :: σ.body, a.args.length = ar a.pred
  answer_intensional : IsIntensional program answer
  linear : IsLinear program

/-! ## Instances -/

/-- The measured part of the input: a database `D`, a tuple `t̄`, and a bag `(D', μ)`
given as a finite set of pairs `(α, k)` with `α ∈ D'` and `k = μ(α)`. -/
structure Instance where
  db : Finset Fact
  tuple : List ℕ
  bag : Finset (Fact × ℕ)

/-- Length of the binary representation of a natural number (at least one bit). -/
def numSize (n : ℕ) : ℕ := max 1 n.size

/-- Size of a fact: its predicate name plus each of its constants, in binary. -/
def factSize (f : Fact) : ℕ := numSize f.pred + (f.args.map numSize).sum + 1

/-- Size of an instance: sum of the sizes of the facts of `D`, of the constants of `t̄`,
and of the pairs `(α, k)` of the bag, with `k` in binary. -/
def size (I : Instance) : ℕ :=
  (I.db.val.map factSize).sum + (I.tuple.map numSize).sum
    + (I.bag.val.map (fun p => factSize p.1 + numSize p.2)).sum + 1

/-! ## Semantics: proof trees -/

/-- A finite rooted tree whose nodes are labeled by facts; the children of a node are
listed in order. -/
inductive PTree where
  | node : Fact → List PTree → PTree

/-- The label of the root of a tree. -/
def PTree.label : PTree → Fact
  | .node a _ => a

mutual
/-- The labels of the leaves of a tree, one entry per leaf. -/
def PTree.leaves : PTree → List Fact
  | .node a [] => [a]
  | .node _ (c :: cs) => PTree.leavesList (c :: cs)

/-- The concatenation of the leaf labels of a list of trees. -/
def PTree.leavesList : List PTree → List Fact
  | [] => []
  | t :: ts => t.leaves ++ PTree.leavesList ts
end

/-- `LabelOccurs b T`: some node of `T` (possibly its root) is labeled `b`. -/
inductive LabelOccurs (b : Fact) : PTree → Prop
  | root (cs : List PTree) : LabelOccurs b (.node b cs)
  | child (a : Fact) (cs : List PTree) (c : PTree) :
      c ∈ cs → LabelOccurs b c → LabelOccurs b (.node a cs)

/-- Applying a variable assignment `h` to an atom. -/
def Atom.inst (h : ℕ → ℕ) (a : Atom) : Fact := ⟨a.pred, a.args.map h⟩

/-- `dom(D)`: constants occurring in `D`. -/
def InDom (D : Finset Fact) (c : ℕ) : Prop := ∃ f ∈ D, c ∈ f.args

/-- `α ∈ base(D, Σ)`: the predicate of `α` is in `sch(Σ)`, it has the right arity, and
all its constants are in `dom(D)`. -/
def InBase (Q : Param) (D : Finset Fact) (α : Fact) : Prop :=
  OccursIn Q.program α.pred ∧ α.args.length = Q.ar α.pred ∧ ∀ c ∈ α.args, InDom D c

/-- Definition 2.1 (without the root condition): `T` is a proof tree w.r.t. `D` and `Σ`.
Every label is in `base(D, Σ)`; every leaf is labeled by a fact of `D`; every node with
children `u₁, …, uₙ` (`n ≥ 1`) is justified by a rule `R₀(x̄₀) :– R₁(x̄₁), …, Rₙ(x̄ₙ)` of `Σ`
and an assignment `h` with `λ(v) = R₀(h(x̄₀))` and `λ(uᵢ) = Rᵢ(h(x̄ᵢ))`. -/
inductive IsProofTree (Q : Param) (D : Finset Fact) : PTree → Prop
  | leaf (a : Fact) : InBase Q D a → a ∈ D → IsProofTree Q D (.node a [])
  | step (a : Fact) (cs : List PTree) (σ : Rule) (h : ℕ → ℕ) :
      InBase Q D a → cs ≠ [] → σ ∈ Q.program →
      a = σ.head.inst h →
      cs.map PTree.label = σ.body.map (Atom.inst h) →
      (∀ c ∈ cs, IsProofTree Q D c) →
      IsProofTree Q D (.node a cs)

/-- Definition 2.3: no node has a proper descendant with the same label. -/
inductive NonRecursive : PTree → Prop
  | mk (a : Fact) (cs : List PTree) :
      (∀ c ∈ cs, ¬ LabelOccurs a c) → (∀ c ∈ cs, NonRecursive c) →
      NonRecursive (.node a cs)

/-- `bagsupport(T) = (D', μ)`, with `(D', μ)` given as a set of pairs: for every fact `α`,
the number of leaves of `T` labeled `α` is `k` if `(α, k)` is in the bag, and `0` if no
pair of the bag has first component `α`. -/
def BagSupportEq (T : PTree) (bag : Finset (Fact × ℕ)) : Prop :=
  (∀ α k, (α, k) ∈ bag → T.leaves.count α = k) ∧
  (∀ α, (∀ k, (α, k) ∉ bag) → T.leaves.count α = 0)

/-! ## The decision problem -/

/-- Well-formedness of the input: `D` is a database over `edb(Σ)`, `t̄ ∈ dom(D)^{ar(R)}`,
and the bag is a bag `(D', μ)` with `D' ⊆ D` and `μ : D' → ℕ⁺` (each fact has at most
one multiplicity, and multiplicities are positive). -/
def WellFormedInput (Q : Param) (I : Instance) : Prop :=
  (∀ f ∈ I.db, IsExtensional Q.program f.pred ∧ f.args.length = Q.ar f.pred) ∧
  I.tuple.length = Q.ar Q.answer ∧ (∀ c ∈ I.tuple, InDom I.db c) ∧
  (∀ p ∈ I.bag, p.1 ∈ I.db ∧ 1 ≤ p.2) ∧
  (∀ α k k', (α, k) ∈ I.bag → (α, k') ∈ I.bag → k = k')

/-- Yes-instances of `WhyMultiplicity_NR[Q]`: the input is well formed and
`(D', μ) ∈ whymult_NR(t̄, D, Q)`, i.e. there is a non-recursive proof tree of `R(t̄)`
w.r.t. `D` and `Σ` whose bagsupport is `(D', μ)`. -/
def IsYes (Q : Param) (I : Instance) : Prop :=
  WellFormedInput Q I ∧
  ∃ T : PTree,
    T.label = ⟨Q.answer, I.tuple⟩ ∧ IsProofTree Q I.db T ∧ NonRecursive T ∧
    BagSupportEq T I.bag

end Problem
