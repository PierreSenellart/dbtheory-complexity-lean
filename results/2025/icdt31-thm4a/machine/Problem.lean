import Mathlib

/-!
# Answering temporal datalog (datalog^○◇) queries, data complexity

For every fixed datalog^○◇ query `(π, G)` (Artale, Gnatenko, Ryzhikov, Zakharyaschev,
"On Deciding the Data Complexity of Answering Linear Monadic Datalog Queries with LTL
Operators", Section 2 and Section 2.1), the answering problem takes as input a temporal
database `D`, a tuple `d̄` of objects and a timestamp `ℓ ∈ tem(D)`, and asks whether
`⟨d̄, ℓ⟩` is a certain answer to `(π, G)` over `D`, i.e. whether `D, π, ℓ ⊨ G(d̄)`.

Relation symbols, variables and domain objects are all represented by natural numbers.
-/

namespace Problem

/-! ## Syntax of datalog^○◇ -/

/-- The temporal operators `○` (next), `○⁻` (previous), `◇` (sometime in the future)
and `◇⁻` (sometime in the past). -/
inductive Op where
  | next
  | prev
  | future
  | past
  deriving DecidableEq, Repr

/-- An atom `R(Z₁, …, Zₘ)`: a relation symbol applied to a tuple of variables. -/
structure Atom where
  rel : ℕ
  args : List ℕ
  deriving DecidableEq, Repr

/-- A temporalised atom `O* R(U)`: an arbitrary finite sequence of temporal operators
(outermost operator first) prefixed to an atom. -/
structure Literal where
  ops : List Op
  atom : Atom
  deriving DecidableEq, Repr

/-- A rule `C(X) ← O* R₁(U₁) ∧ ⋯ ∧ O* Rₛ(Uₛ)` (rule (11) of the paper). -/
structure Rule where
  head : Atom
  body : List Literal
  deriving DecidableEq, Repr

/-- A datalog^○◇ query `(π, G)`: a program `π` (a finite set of rules, given as a list)
and a goal predicate `G`. -/
structure Query where
  rules : List Rule
  goal : ℕ
  deriving DecidableEq, Repr

namespace Query

/-- All atoms occurring in the program (heads and bodies). -/
def atoms (q : Query) : List Atom :=
  q.rules.flatMap (fun r => r.head :: r.body.map (·.atom))

/-- `IDB(π)`: the relation symbols occurring in rule heads. -/
def idb (q : Query) : List ℕ :=
  q.rules.map (fun r => r.head.rel)

/-- `R` is used in `π` with arity `n`. -/
def HasArity (q : Query) (R n : ℕ) : Prop :=
  ∃ a ∈ q.atoms, a.rel = R ∧ a.args.length = n

/-- `R ∈ EDB(π)`: `R` occurs in `π` but not in any rule head. -/
def IsEDB (q : Query) (R : ℕ) : Prop :=
  (∃ a ∈ q.atoms, a.rel = R) ∧ R ∉ q.idb

/-- Well-formedness of a datalog^○◇ query:
* every relation symbol is used in `π` with a single arity;
* every rule body is a non-empty conjunction, and every variable of the head of a rule
  occurs in its body;
* the goal predicate `G` is an IDB predicate of `π`. -/
def WellFormed (q : Query) : Prop :=
  (∀ a ∈ q.atoms, ∀ b ∈ q.atoms, a.rel = b.rel → a.args.length = b.args.length) ∧
  (∀ r ∈ q.rules, r.body ≠ [] ∧ ∀ x ∈ r.head.args, ∃ l ∈ r.body, x ∈ l.atom.args) ∧
  q.goal ∈ q.idb

end Query

/-- The variables of a rule. -/
def Rule.vars (r : Rule) : List ℕ :=
  r.head.args ++ r.body.flatMap (fun l => l.atom.args)

/-! ## Temporal databases and inputs -/

/-- A ground atom `R(d₁, …, dₘ)` over domain objects. -/
structure GroundAtom where
  rel : ℕ
  args : List ℕ
  deriving DecidableEq, Repr

/-- An input of the answering problem for a fixed query:
* a temporal database `D = ⟨D_l, …, D_r⟩`, given by its first timestamp `l = start`
  and the list of its slices `slices = [D_l, …, D_r]`, each slice being a finite set of
  ground atoms given as a list;
* the candidate tuple of objects `d̄ = tuple`;
* the timestamp `ℓ = time`. -/
structure Instance where
  start : ℤ
  slices : List (List GroundAtom)
  tuple : List ℕ
  time : ℤ
  deriving DecidableEq, Repr

namespace Instance

/-- The last timestamp `r` of the temporal database, so that `tem(D) = [l, r]`. -/
def last (I : Instance) : ℤ := I.start + (I.slices.length : ℤ) - 1

/-- `R(d̄) ∈ D_t` (slices outside `tem(D)` are empty). -/
def Fact (I : Instance) (t : ℤ) (R : ℕ) (args : List ℕ) : Prop :=
  ∃ i : ℕ, I.start + (i : ℤ) = t ∧ ∃ s, I.slices[i]? = some s ∧ (⟨R, args⟩ : GroundAtom) ∈ s

/-- `d ∈ Δ_D`: the object `d` occurs in some atom of some slice of `D`. -/
def InDomain (I : Instance) (d : ℕ) : Prop :=
  ∃ s ∈ I.slices, ∃ a ∈ s, d ∈ a.args

end Instance

/-! ## Semantics -/

/-- Truth of `O* φ` at time `t`, where `P t'` is the truth of `φ` at time `t'`
(clauses (8), (9) of the paper and their symmetric versions). -/
def evalOps (P : ℤ → Prop) : List Op → ℤ → Prop
  | [], t => P t
  | Op.next :: os, t => evalOps P os (t + 1)
  | Op.prev :: os, t => evalOps P os (t - 1)
  | Op.future :: os, t => ∃ t', t < t' ∧ evalOps P os t'
  | Op.past :: os, t => ∃ t', t' < t ∧ evalOps P os t'

/-- The ground atom `R(d̄)` belongs to slice `t` of the temporal database over
`EDB(π) ∪ IDB(π)` made of the EDB atoms of `D` and the IDB atoms given by `E`. -/
def Holds (q : Query) (I : Instance) (E : ℤ → ℕ → List ℕ → Prop)
    (t : ℤ) (R : ℕ) (args : List ℕ) : Prop :=
  (R ∈ q.idb ∧ E t R args) ∨ (R ∉ q.idb ∧ I.Fact t R args)

/-- `E` (given by its IDB atoms; its EDB atoms are those of `D`) is a model of `π` and `D`:
* `E` is an enrichment of `D`: its IDB atoms are atoms over `IDB(π)` with the right arity
  whose objects belong to `Δ_D` (so that `Δ_E = Δ_D`);
* every rule of `π` is satisfied at every time point `t ∈ ℤ` and for every assignment of
  objects of `Δ_E = Δ_D` to its variables. -/
def IsModel (q : Query) (I : Instance) (E : ℤ → ℕ → List ℕ → Prop) : Prop :=
  (∀ t R args, E t R args →
      R ∈ q.idb ∧ q.HasArity R args.length ∧ ∀ d ∈ args, I.InDomain d) ∧
  (∀ r ∈ q.rules, ∀ t : ℤ, ∀ ν : ℕ → ℕ, (∀ v ∈ r.vars, I.InDomain (ν v)) →
      (∀ l ∈ r.body,
        evalOps (fun t' => Holds q I E t' l.atom.rel (l.atom.args.map ν)) l.ops t) →
      Holds q I E t r.head.rel (r.head.args.map ν))

/-- `D, π, ℓ ⊨ G(d̄)`: `G(d̄)` holds at `ℓ` in every model of `π` and `D`. -/
def CertainAnswer (q : Query) (I : Instance) : Prop :=
  ∀ E : ℤ → ℕ → List ℕ → Prop, IsModel q I E → E I.time q.goal I.tuple

/-! ## The problem -/

/-- The fixed part: a well-formed datalog^○◇ query `(π, G)`. -/
def Param : Type := {q : Query // q.WellFormed}

/-- Length of the binary representation of a natural number (at least one bit). -/
def natBits (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Length of the binary representation of an integer: a sign bit and the bits of its
absolute value. -/
def intBits (z : ℤ) : ℕ := 1 + natBits z.natAbs

/-- Size of a ground atom: its relation symbol and its arguments in binary, plus one
delimiter per item. -/
def atomSize (a : GroundAtom) : ℕ :=
  1 + natBits a.rel + (a.args.map (fun d => 1 + natBits d)).sum

/-- Size of an input: the binary encodings of `l` and `ℓ`, one delimiter per slice
(so that the length `|tem(D)|` of the timeline is counted), the sizes of all atoms of all
slices, and the binary encodings of the objects of the tuple. -/
def size (I : Instance) : ℕ :=
  intBits I.start + intBits I.time +
  (I.slices.map (fun s => 1 + (s.map atomSize).sum)).sum +
  (I.tuple.map (fun d => 1 + natBits d)).sum

/-- Yes-instances of the answering problem for the fixed query `(π, G)`:
* `D` is a temporal database, i.e. `l < r`;
* `D` is over `EDB(π)`: each of its atoms uses an EDB relation symbol of `π`
  with the arity it has in `π`;
* `ℓ ∈ tem(D)`;
* `d̄ ∈ Δ_D^k` where `k` is the arity of `G`;
* `⟨d̄, ℓ⟩` is a certain answer to `(π, G)` over `D`. -/
def IsYes (p : Param) (I : Instance) : Prop :=
  I.start < I.last ∧
  (∀ s ∈ I.slices, ∀ a ∈ s, p.1.IsEDB a.rel ∧ p.1.HasArity a.rel a.args.length) ∧
  (I.start ≤ I.time ∧ I.time ≤ I.last) ∧
  p.1.HasArity p.1.goal I.tuple.length ∧
  (∀ d ∈ I.tuple, I.InDomain d) ∧
  CertainAnswer p.1 I

end Problem
