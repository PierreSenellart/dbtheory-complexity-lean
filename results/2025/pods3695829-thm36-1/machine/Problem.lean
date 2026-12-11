import Mathlib

/-!
# WhyMultiplicity_ALL[C] for C ∈ {Dat, LDat}, in data complexity

Family of decision problems `WhyMultiplicity_ALL[Q]`, one for each Datalog query `Q`
from the class `C` (Calautti, Livshits, Pieris, Schneider, *Below and Above Why-Provenance
for Datalog Queries*, PODS 2024, Section 3.3, Theorem 3.6 item (1)).

Constants and variables are both represented by natural numbers (in two different roles:
rule atoms carry variables, facts carry constants, so rule atoms are constant-free).
-/

namespace Problem

/-- A relation name (predicate) together with its arity: `R/n`. -/
structure Pred where
  name : ℕ
  arity : ℕ
  deriving DecidableEq

/-- A (constant-free) relational atom `R(x̄)` occurring in a rule; `args` are variables. -/
structure RAtom where
  pred : Pred
  args : List ℕ
  deriving DecidableEq

/-- A fact `R(c̄)`: an atom whose arguments are constants. -/
structure Fact where
  pred : Pred
  args : List ℕ
  deriving DecidableEq

/-- A Datalog rule `R₀(x̄₀) :– R₁(x̄₁), …, Rₙ(x̄ₙ)`; the body is the sequence of its atoms. -/
structure Rule where
  head : RAtom
  body : List RAtom

/-- A Datalog program: a finite set of rules (given as a list; only membership matters). -/
abbrev Program := List Rule

/-- A Datalog query `Q = (Σ, R)`. -/
structure Query where
  prog : Program
  ans : Pred

/-- An atom has the right number of arguments for its predicate. -/
def RAtom.WellFormed (a : RAtom) : Prop := a.args.length = a.pred.arity

/-- Well-formed rule: body of length `n ≥ 1`, atoms respect arities, and every variable of
the head occurs in the body. -/
def Rule.WellFormed (σ : Rule) : Prop :=
  σ.body ≠ [] ∧ σ.head.WellFormed ∧ (∀ a ∈ σ.body, a.WellFormed) ∧
    ∀ x ∈ σ.head.args, ∃ a ∈ σ.body, x ∈ a.args

/-- `R ∈ idb(Σ)`: some rule of `Σ` has `R` in its head. -/
def idb (P : Program) (R : Pred) : Prop := ∃ σ ∈ P, σ.head.pred = R

/-- `R ∈ sch(Σ)`: `R` occurs in some rule of `Σ`. -/
def sch (P : Program) (R : Pred) : Prop :=
  ∃ σ ∈ P, σ.head.pred = R ∨ ∃ a ∈ σ.body, a.pred = R

/-- `R ∈ edb(Σ)`: `R` occurs in `Σ` but in no rule head. -/
def edb (P : Program) (R : Pred) : Prop := sch P R ∧ ¬ idb P R

/-- A Datalog query `(Σ, R)`: every rule well-formed and `R ∈ idb(Σ)`. -/
def Query.WellFormed (Q : Query) : Prop :=
  (∀ σ ∈ Q.prog, σ.WellFormed) ∧ idb Q.prog Q.ans

/-- A program is linear if every rule body has at most one atom over `idb(Σ)`
(atoms counted with their positions in the body). -/
def Program.Linear (P : Program) : Prop :=
  ∀ σ ∈ P, ∀ i j : Fin σ.body.length,
    idb P σ.body[i].pred → idb P σ.body[j].pred → i = j

/-- The two classes of queries of Theorem 3.6 (1). -/
inductive Case
  | Dat
  | LDat
  deriving DecidableEq

/-- Membership of a query in the class `C`: `Dat` = all Datalog queries,
`LDat` = linear Datalog queries. -/
def Case.Mem : Case → Query → Prop
  | .Dat, _ => True
  | .LDat, Q => Q.prog.Linear

/-- The fixed part: a class `C ∈ {Dat, LDat}` and a Datalog query from `C`. -/
structure Param where
  case : Case
  query : Query
  wf : query.WellFormed
  mem : case.Mem query

/-- The case (class of queries) of a fixed part. -/
def caseOf (p : Param) : Case := p.case

/-- `c ∈ dom(D)`: the constant `c` occurs in some fact of `D`. -/
def inDom (D : List Fact) (c : ℕ) : Prop := ∃ f ∈ D, c ∈ f.args

/-- `α ∈ base(D, Σ)`: predicate in `sch(Σ)`, right arity, constants from `dom(D)`. -/
def inBase (P : Program) (D : List Fact) (α : Fact) : Prop :=
  sch P α.pred ∧ α.args.length = α.pred.arity ∧ ∀ c ∈ α.args, inDom D c

/-- Instantiation of a rule atom by a mapping `h` from variables to constants. -/
def RAtom.inst (h : ℕ → ℕ) (a : RAtom) : Fact := ⟨a.pred, a.args.map h⟩

/-- Finite labeled rooted trees: a node labeled by a fact with its list of children. -/
inductive PTree
  | node : Fact → List PTree → PTree

/-- The label of the root. -/
def PTree.label : PTree → Fact
  | .node α _ => α

mutual
/-- The list of the labels of the leaves (with repetitions, one entry per leaf). -/
def PTree.leaves : PTree → List Fact
  | .node α [] => [α]
  | .node _ (c :: cs) => PTree.leavesList (c :: cs)
/-- Concatenation of the leaf lists of a list of trees. -/
def PTree.leavesList : List PTree → List Fact
  | [] => []
  | c :: cs => c.leaves ++ PTree.leavesList cs
end

/-- `T` is a proof tree w.r.t. `D` and `Σ` (Definition 2.1, conditions (2) and (3), and all
labels in `base(D, Σ)`); the root condition (1) is imposed separately via `PTree.label`. -/
inductive IsProofTree (P : Program) (D : List Fact) : PTree → Prop
  | leaf (α : Fact) : inBase P D α → α ∈ D → IsProofTree P D (.node α [])
  | step (α : Fact) (cs : List PTree) (σ : Rule) (h : ℕ → ℕ) :
      inBase P D α → cs ≠ [] → σ ∈ P → σ.head.inst h = α →
      σ.body.map (RAtom.inst h) = cs.map PTree.label →
      (∀ c ∈ cs, IsProofTree P D c) → IsProofTree P D (.node α cs)

/-- The measured part: a database `D`, a tuple `t̄`, and a bag `(D', µ)` given as a set of
pairs `(α, k)` (as a list) with `k` the multiplicity of `α`. -/
structure Instance where
  db : List Fact
  tuple : List ℕ
  bag : List (Fact × ℕ)

/-- Length of the binary representation of a natural number (at least one bit). -/
def numSize (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a fact: its predicate name and arity, and its constants, in binary. -/
def factSize (f : Fact) : ℕ :=
  1 + numSize f.pred.name + numSize f.pred.arity + (f.args.map numSize).sum

/-- Size of an instance: total binary size of the database, the tuple and the bag
(multiplicities in binary). -/
def size (I : Instance) : ℕ :=
  1 + (I.db.map factSize).sum + (I.tuple.map numSize).sum +
    (I.bag.map (fun p => factSize p.1 + numSize p.2)).sum

/-- Yes-instances of `WhyMultiplicity_ALL[Q]` for `Q = (Σ, R)`: `D` is a database over
`edb(Σ)`, `t̄ ∈ dom(D)^{ar(R)}`, the pairs define a bag `(D', µ)` with `D' ⊆ D` and
`µ : D' → ℕ⁺`, and some proof tree of `R(t̄)` w.r.t. `D` and `Σ` has bagsupport `(D', µ)`. -/
def IsYes (p : Param) (I : Instance) : Prop :=
  let P := p.query.prog
  let R := p.query.ans
  -- `D` is a database over `edb(Σ)`
  (∀ f ∈ I.db, edb P f.pred ∧ f.args.length = f.pred.arity) ∧
  -- `t̄ ∈ dom(D)^{ar(R)}`
  I.tuple.length = R.arity ∧ (∀ c ∈ I.tuple, inDom I.db c) ∧
  -- `(D', µ)` is a bag with `D' ⊆ D` and `µ` a function into the positive integers
  (∀ q ∈ I.bag, q.1 ∈ I.db ∧ 0 < q.2) ∧
  (∀ α k k', (α, k) ∈ I.bag → (α, k') ∈ I.bag → k = k') ∧
  -- `(D', µ) ∈ whymult_ALL(t̄, D, Q)`
  ∃ T : PTree, IsProofTree P I.db T ∧ T.label = ⟨R, I.tuple⟩ ∧
    (∀ α k, (α, k) ∈ I.bag → T.leaves.count α = k) ∧
    (∀ α, (∀ k, (α, k) ∉ I.bag) → T.leaves.count α = 0)

end Problem
