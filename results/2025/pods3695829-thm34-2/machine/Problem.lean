import Mathlib

/-!
# WhyMinimal_PT[Q] for linear Datalog queries Q

Formalization of the family of decision problems `WhyMinimal_PT[Q]`
(Calautti, Livshits, Pieris, Schneider, "Below and Above Why-Provenance for
Datalog Queries", PODS 2024, Section 3.2), where `PT ∈ {ALL, NR, UN}` is a
class of proof trees and `Q` ranges over linear Datalog queries (the class
`LDat`). The pair `(PT, Q)` is the fixed part of the input; the database `D`,
the tuple `t̄` and the candidate subset `D'` form the measured part.
-/

namespace Problem

/-! ## Syntax -/

/-- A relation name with its associated arity (`R/n`). Relation names are
natural numbers; a predicate is identified by its name together with its
arity. -/
structure Pred where
  name : ℕ
  arity : ℕ
  deriving DecidableEq, Repr

/-- A relational atom `R(t̄)` whose terms are taken from `τ`. -/
structure Atom (τ : Type) where
  pred : Pred
  args : List τ
  deriving DecidableEq, Repr

/-- Constants are natural numbers (the countably infinite set `C`). -/
abbrev Const := ℕ

/-- Variables are natural numbers (the countably infinite set `V`). -/
abbrev Var := ℕ

/-- A fact: an atom with only constants. -/
abbrev Fact := Atom Const

/-- A database is a finite set of facts. -/
abbrev Database := Finset Fact

/-- An atom is well-formed if its tuple of terms has the arity of its
predicate. -/
def Atom.WellFormed {τ : Type} (a : Atom τ) : Prop :=
  a.args.length = a.pred.arity

/-- A Datalog rule `R₀(x̄₀) :- R₁(x̄₁), …, Rₙ(x̄ₙ)` with constant-free atoms;
the body is the list of body atoms. -/
structure Rule where
  head : Atom Var
  body : List (Atom Var)
  deriving DecidableEq, Repr

/-- Syntactic conditions on a rule: `n ≥ 1`, all atoms well-formed, and each
variable of the head occurs in some body atom. -/
def Rule.WellFormed (σ : Rule) : Prop :=
  σ.body ≠ [] ∧ σ.head.WellFormed ∧ (∀ a ∈ σ.body, a.WellFormed) ∧
    ∀ x ∈ σ.head.args, ∃ a ∈ σ.body, x ∈ a.args

/-- A Datalog program: a finite set of rules. -/
abbrev Program := Finset Rule

/-- A program is well-formed if each of its rules is. -/
def Program.WellFormed (prog : Program) : Prop :=
  ∀ σ ∈ prog, σ.WellFormed

/-- `idb(Σ)`: the predicates occurring in the head of some rule of `Σ`. -/
def idb (prog : Program) : Set Pred :=
  {P | ∃ σ ∈ prog, σ.head.pred = P}

/-- `sch(Σ)`: the predicates occurring in `Σ`. -/
def sch (prog : Program) : Set Pred :=
  {P | ∃ σ ∈ prog, σ.head.pred = P ∨ ∃ a ∈ σ.body, a.pred = P}

/-- `edb(Σ)`: the predicates occurring in `Σ` that are not intensional. -/
def edb (prog : Program) : Set Pred :=
  sch prog \ idb prog

/-- A program is linear if, for each rule, its body contains at most one
atom over `idb(Σ)` (the body being treated as the set of its atoms). -/
def Program.Linear (prog : Program) : Prop :=
  ∀ σ ∈ prog, ∀ a ∈ σ.body, ∀ b ∈ σ.body, a.pred ∈ idb prog → b.pred ∈ idb prog → a = b

/-- The active domain `dom(D)` of a database. -/
def dom (D : Database) : Set Const :=
  {c | ∃ f ∈ D, c ∈ f.args}

/-- `base(D, Σ)`: the facts `R(t̄)` with `R ∈ sch(Σ)` and `t̄ ∈ dom(D)^{ar(R)}`. -/
def base (D : Database) (prog : Program) : Set Fact :=
  {f | f.pred ∈ sch prog ∧ f.WellFormed ∧ ∀ c ∈ f.args, c ∈ dom D}

/-- A database is over a set of predicates `S` if each of its facts is a
well-formed fact over a predicate of `S`. -/
def DatabaseOver (D : Database) (S : Set Pred) : Prop :=
  ∀ f ∈ D, f.pred ∈ S ∧ f.WellFormed

/-- Application of a function `h` from variables to constants to an atom. -/
def Atom.subst (h : Var → Const) (a : Atom Var) : Fact :=
  ⟨a.pred, a.args.map h⟩

/-! ## Proof trees -/

/-- A finite labeled rooted tree whose nodes are `Fin size`. Each node other
than the root has a parent; an edge goes from a node to each of its children.
The well-formedness conditions are in `LabeledTree.IsTree`. -/
structure LabeledTree where
  size : ℕ
  root : Fin size
  parent : Fin size → Option (Fin size)
  label : Fin size → Fact

namespace LabeledTree

variable (T : LabeledTree)

/-- The (directed) edge relation: `Edge u w` iff `w` is a child of `u`. -/
def Edge (u w : Fin T.size) : Prop :=
  T.parent w = some u

/-- The parent function describes a rooted tree with root `T.root`: the root
is exactly the node without parent, and following parents strictly decreases
a rank, so that there is no cycle. -/
def IsTree : Prop :=
  T.parent T.root = none ∧ (∀ v, T.parent v = none → v = T.root) ∧
    ∃ rank : Fin T.size → ℕ, ∀ v p, T.parent v = some p → rank p < rank v

/-- A node is a leaf if it has no child. -/
def IsLeaf (v : Fin T.size) : Prop :=
  ∀ u, ¬ T.Edge v u

/-- `support(T)`: the set of facts labeling the leaves of `T`. -/
def support : Set Fact :=
  {f | ∃ v, T.IsLeaf v ∧ T.label v = f}

/-- The nodes of the subtree `T[v]`: the nodes reachable from `v` (including
`v` itself). -/
def InSubtree (v w : Fin T.size) : Prop :=
  Relation.ReflTransGen T.Edge v w

/-- `T[v] ≈ T[u]`: there is a bijection between the nodes of the subtrees
rooted at `v` and at `u` that preserves labels and edges in both
directions. -/
def SubtreeIso (v u : Fin T.size) : Prop :=
  ∃ e : {w // T.InSubtree v w} ≃ {w // T.InSubtree u w},
    (∀ w, T.label (e w).1 = T.label w.1) ∧
      ∀ a b, T.Edge a.1 b.1 ↔ T.Edge (e a).1 (e b).1

/-- Definition 2.1: `T` is a proof tree of the fact `α` w.r.t. the database
`D` and the program `Σ`. -/
def IsProofTree (prog : Program) (D : Database) (α : Fact) : Prop :=
  T.IsTree ∧
  -- labels range over `base(D, Σ)`
  (∀ v, T.label v ∈ base D prog) ∧
  -- (1) the root is labeled with `α`
  T.label T.root = α ∧
  -- (2) leaves are labeled with database facts
  (∀ v, T.IsLeaf v → T.label v ∈ D) ∧
  -- (3) a node with `n ≥ 1` children `u₁, …, uₙ` is obtained by a rule
  (∀ v, (∃ u, T.Edge v u) →
    ∃ σ ∈ prog, ∃ h : Var → Const,
      ∃ e : Fin σ.body.length ≃ {u // T.Edge v u},
        T.label v = σ.head.subst h ∧
          ∀ i, T.label (e i).1 = (σ.body.get i).subst h)

/-- Definition 2.3: non-recursive trees, i.e., no two nodes such that one is a
proper descendant of the other carry the same label. -/
def NonRecursive : Prop :=
  ∀ v u, Relation.TransGen T.Edge v u → T.label v ≠ T.label u

/-- Definition 2.5: unambiguous trees, i.e., any two nodes carrying the same
label have isomorphic subtrees. -/
def Unambiguous : Prop :=
  ∀ v u, T.label v = T.label u → T.SubtreeIso v u

end LabeledTree

/-! ## Cases and the fixed part -/

/-- The classes of proof trees: all (`ALL`), non-recursive (`NR`), and
unambiguous (`UN`). -/
inductive Case
  | ALL
  | NR
  | UN
  deriving DecidableEq, Repr

/-- Membership of a tree in the class of proof trees given by the case. -/
def Case.Mem : Case → LabeledTree → Prop
  | .ALL, _ => True
  | .NR, T => T.NonRecursive
  | .UN, T => T.Unambiguous

/-- The fixed part of the input: a class `PT` of proof trees and a linear
Datalog query `Q = (Σ, R)`, i.e., a (well-formed) linear Datalog program `Σ`
and a predicate `R ∈ idb(Σ)`. -/
structure Param where
  case : Case
  program : Program
  answer : Pred
  wellFormed : program.WellFormed
  linear : program.Linear
  answer_idb : answer ∈ idb program

/-- The case (class of proof trees) of a value of the fixed part. -/
def caseOf (p : Param) : Case :=
  p.case

/-! ## The measured part -/

/-- The measured part of the input: a database `D`, a tuple `t̄` and a
database `D'` (the candidate member of the whyminimal-provenance). -/
structure Instance where
  database : Finset Fact
  tuple : List Const
  candidate : Finset Fact

/-- Length of the binary representation of a natural number. -/
def binLen (n : ℕ) : ℕ :=
  Nat.log2 n + 1

/-- Size of a fact: one symbol for the fact, the binary lengths of the name
and arity of its predicate, and the binary lengths of its constants. -/
def factSize (f : Fact) : ℕ :=
  1 + binLen f.pred.name + binLen f.pred.arity + (f.args.map binLen).sum

/-- Size of an instance: total size of the facts of `D` and `D'` and of the
constants of `t̄`. -/
def size (I : Instance) : ℕ :=
  (I.database.sum factSize) + (I.tuple.map binLen).sum + (I.candidate.sum factSize)

/-! ## Whyminimal-provenance and yes-instances -/

/-- A proof tree `T` of `α` is `PT`-minimal if there is no proof tree
`T' ∈ PT` of `α` whose support is a proper subset of that of `T`. -/
def IsMinimal (pt : Case) (prog : Program) (D : Database) (α : Fact)
    (T : LabeledTree) : Prop :=
  ¬ ∃ T' : LabeledTree, T'.IsProofTree prog D α ∧ pt.Mem T' ∧ T'.support ⊂ T.support

/-- Definition 3.3: `D' ∈ whymin_PT(t̄, D, Q)` for `Q = (Σ, R)`, i.e., `D'` is
the support of a `PT`-minimal proof tree in `PT` of `R(t̄)` w.r.t. `D` and
`Σ`. -/
def InWhyMin (pt : Case) (prog : Program) (R : Pred) (D : Database)
    (t : List Const) (D' : Finset Fact) : Prop :=
  ∃ T : LabeledTree, T.IsProofTree prog D ⟨R, t⟩ ∧ pt.Mem T ∧
    IsMinimal pt prog D ⟨R, t⟩ T ∧ T.support = (D' : Set Fact)

/-- The yes-instances of `WhyMinimal_PT[Q]`: `D` is a database over
`edb(Σ)`, `t̄ ∈ dom(D)^{ar(R)}`, `D' ⊆ D`, and `D' ∈ whymin_PT(t̄, D, Q)`. -/
def IsYes (p : Param) (I : Instance) : Prop :=
  DatabaseOver I.database (edb p.program) ∧
  I.tuple.length = p.answer.arity ∧ (∀ c ∈ I.tuple, c ∈ dom I.database) ∧
  I.candidate ⊆ I.database ∧
  InWhyMin p.case p.program p.answer I.database I.tuple I.candidate

end Problem
