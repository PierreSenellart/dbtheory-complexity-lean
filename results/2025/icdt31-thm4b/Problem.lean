import Mathlib

/-!
# Answering linear temporal datalog (datalog^○◇) queries, data complexity

For each fixed linear datalog^○◇ query `(π, G)` (Artale, Gnatenko, Ryzhikov,
Zakharyaschev, Section 2.1), the answering problem: given a temporal database `D`
over `EDB(π)`, a tuple `d̄` of objects of `D` and a timestamp `ℓ ∈ tem(D)`, decide
whether `⟨d̄, ℓ⟩` is a certain answer to `(π, G)` over `D`, i.e. `D, π, ℓ ⊨ G(d̄)`.
-/

namespace Problem

/-! ## Syntax -/

/-- A relation symbol: a name together with its arity `m ≥ 0`. -/
structure RelSym where
  name : ℕ
  arity : ℕ
  deriving DecidableEq

/-- A ground atom `R(d₁, …, dₘ)`; objects are natural numbers. -/
structure GroundAtom where
  rel : RelSym
  args : List ℕ
  deriving DecidableEq

/-- An atom `R(Z₁, …, Zₘ)` whose arguments are variables (natural numbers). -/
structure Atom where
  rel : RelSym
  args : List ℕ
  deriving DecidableEq

/-- The temporal operators `○` (next), `○⁻` (previous), `◇` (sometime in the future)
and `◇⁻` (sometime in the past). -/
inductive TOp where
  | next
  | prev
  | future
  | past
  deriving DecidableEq

/-- A temporalised atom `O* R(U)`: an arbitrary sequence of temporal operators
(the head of the list is the outermost operator) applied to an atom. -/
structure TAtom where
  ops : List TOp
  atom : Atom

/-- A rule `C(X) ← O* R₁(U₁) ∧ ⋯ ∧ O* Rₛ(Uₛ)` of datalog^○◇. -/
structure Rule where
  head : Atom
  body : List TAtom

/-- A datalog^○◇ program: a finite set of rules (given as a list). -/
abbrev Program := List Rule

/-- A datalog^○◇ query `(π, G)`: a program and a goal predicate. -/
structure Query where
  prog : Program
  goal : RelSym

/-- `R ∈ IDB(π)`: `R` occurs in the head of some rule of `π`. -/
def IsIDB (π : Program) (R : RelSym) : Prop :=
  ∃ r ∈ π, r.head.rel = R

/-- `R ∈ EDB(π)`: `R` occurs in `π` but is not an IDB relation. -/
def IsEDB (π : Program) (R : RelSym) : Prop :=
  (∃ r ∈ π, ∃ b ∈ r.body, b.atom.rel = R) ∧ ¬ IsIDB π R

/-- Well-formedness of a query: every atom has as many arguments as the arity of its
relation symbol, every rule body is a non-empty conjunction, every head variable
occurs in the body, and the goal is an IDB predicate. -/
def Query.WellFormed (q : Query) : Prop :=
  (∀ r ∈ q.prog,
      r.head.args.length = r.head.rel.arity ∧
      (∀ b ∈ r.body, b.atom.args.length = b.atom.rel.arity) ∧
      r.body ≠ [] ∧
      (∀ x ∈ r.head.args, ∃ b ∈ r.body, x ∈ b.atom.args)) ∧
  IsIDB q.prog q.goal

/-- A rule is linear if its body contains at most one IDB atom. -/
def Rule.IsLinear (π : Program) (r : Rule) : Prop :=
  ∀ i j : Fin r.body.length,
    IsIDB π (r.body.get i).atom.rel → IsIDB π (r.body.get j).atom.rel → i = j

/-- A query is linear if every rule of its program is linear. -/
def Query.IsLinear (q : Query) : Prop :=
  ∀ r ∈ q.prog, r.IsLinear q.prog

/-! ## Temporal databases -/

/-- A temporal database `D = ⟨D_l, …, D_r⟩`: the first timestamp `l` and the list of
slices `D_l, D_{l+1}, …`, each a finite set of ground atoms. -/
structure TemporalDB where
  start : ℤ
  slices : List (Finset GroundAtom)

/-- `R(d̄) ∈ D_ℓ` (with `ℓ ∈ tem(D)`). -/
def TemporalDB.Holds (D : TemporalDB) (ℓ : ℤ) (a : GroundAtom) : Prop :=
  ∃ (i : ℕ) (S : Finset GroundAtom), D.slices[i]? = some S ∧ ℓ = D.start + i ∧ a ∈ S

/-- `ℓ ∈ tem(D) = [l, r]`. -/
def TemporalDB.InTem (D : TemporalDB) (ℓ : ℤ) : Prop :=
  D.start ≤ ℓ ∧ ℓ < D.start + D.slices.length

/-- `d ∈ Δ_D`: the object `d` occurs in some atom of some slice of `D`. -/
def TemporalDB.InDomain (D : TemporalDB) (d : ℕ) : Prop :=
  ∃ S ∈ D.slices, ∃ a ∈ S, d ∈ a.args

/-- `D` is a temporal database over the schema `EDB(π)`: it has `l < r` (at least two
slices) and all its atoms are over relation symbols of `EDB(π)`, with the right arity. -/
def TemporalDB.OverEDB (D : TemporalDB) (π : Program) : Prop :=
  2 ≤ D.slices.length ∧
  ∀ S ∈ D.slices, ∀ a ∈ S, IsEDB π a.rel ∧ a.args.length = a.rel.arity

/-! ## Semantics -/

/-- An infinite temporal database `E = ⟨E_ℓ⟩_{ℓ ∈ ℤ}`, given by its atoms at each
timestamp. -/
abbrev Interp := ℤ → GroundAtom → Prop

/-- `E, ℓ ⊨ O* R(d̄)` for a sequence of temporal operators `O*` and a ground atom. -/
def evalOps (E : Interp) : List TOp → ℤ → GroundAtom → Prop
  | [], ℓ, a => E ℓ a
  | TOp.next :: os, ℓ, a => evalOps E os (ℓ + 1) a
  | TOp.prev :: os, ℓ, a => evalOps E os (ℓ - 1) a
  | TOp.future :: os, ℓ, a => ∃ ℓ', ℓ < ℓ' ∧ evalOps E os ℓ' a
  | TOp.past :: os, ℓ, a => ∃ ℓ', ℓ' < ℓ ∧ evalOps E os ℓ' a

/-- The ground atom obtained from an atom by an assignment of objects to variables. -/
def Atom.ground (a : Atom) (ν : ℕ → ℕ) : GroundAtom :=
  ⟨a.rel, a.args.map ν⟩

/-- `E` is an enrichment of `D` w.r.t. `π`: an infinite temporal database over
`EDB(π) ∪ IDB(π)` with `Δ_E = Δ_D`, whose `EDB(π)`-atoms are exactly those of `D`. -/
def IsEnrichment (π : Program) (D : TemporalDB) (E : Interp) : Prop :=
  (∀ ℓ a, E ℓ a → (IsEDB π a.rel ∨ IsIDB π a.rel) ∧ a.args.length = a.rel.arity) ∧
  (∀ ℓ a, E ℓ a → ∀ d ∈ a.args, D.InDomain d) ∧
  (∀ ℓ a, IsEDB π a.rel → (E ℓ a ↔ D.Holds ℓ a))

/-- `E ⊨ C(X) ← ψ(X, U)`: for every `ℓ ∈ ℤ` and every assignment of objects of
`Δ_E = Δ_D` to the variables of the rule, if the body holds at `ℓ` then so does the
head. -/
def SatisfiesRule (D : TemporalDB) (E : Interp) (r : Rule) : Prop :=
  ∀ (ℓ : ℤ) (ν : ℕ → ℕ),
    (∀ x ∈ r.head.args, D.InDomain (ν x)) →
    (∀ b ∈ r.body, ∀ x ∈ b.atom.args, D.InDomain (ν x)) →
    (∀ b ∈ r.body, evalOps E b.ops ℓ (b.atom.ground ν)) →
    E ℓ (r.head.ground ν)

/-- `E` is a model of `π` and `D`. -/
def IsModel (π : Program) (D : TemporalDB) (E : Interp) : Prop :=
  IsEnrichment π D E ∧ ∀ r ∈ π, SatisfiesRule D E r

/-- `D, π, ℓ ⊨ C(d̄)`: `C(d̄)` holds at `ℓ` in every model of `π` and `D`. -/
def Entails (π : Program) (D : TemporalDB) (ℓ : ℤ) (a : GroundAtom) : Prop :=
  ∀ E : Interp, IsModel π D E → E ℓ a

/-! ## The problem -/

/-- The fixed part of the input: a linear datalog^○◇ query `(π, G)`. -/
def Param : Type := {q : Query // q.WellFormed ∧ q.IsLinear}

/-- The measured part of the input: a temporal database `D` (first timestamp and list
of slices), a tuple `d̄ = (d₁, …, d_k)` of objects, and a timestamp `ℓ`. -/
structure Instance where
  db : TemporalDB
  tuple : List ℕ
  time : ℤ

/-- Binary length of a natural number (at least one bit). -/
def natBits (n : ℕ) : ℕ := Nat.size n + 1

/-- Binary length of an integer, with a sign bit. -/
def intBits (z : ℤ) : ℕ := Nat.size z.natAbs + 2

/-- Encoding length of a ground atom: its relation symbol and its arguments. -/
def GroundAtom.bits (a : GroundAtom) : ℕ :=
  natBits a.rel.name + natBits a.rel.arity + (a.args.map natBits).sum

/-- Size of an instance: the binary encoding length of the first timestamp, of every
slice (one unit per slice plus the encoding of its atoms), of the tuple and of the
timestamp. -/
def size (I : Instance) : ℕ :=
  intBits I.db.start +
  (I.db.slices.map fun S => 1 + S.sum GroundAtom.bits).sum +
  (I.tuple.map natBits).sum +
  intBits I.time

/-- Yes-instances for the query `(π, G)`: `D` is a temporal database over `EDB(π)`,
`d̄ ∈ Δ_D^k` with `k` the arity of `G`, `ℓ ∈ tem(D)`, and `⟨d̄, ℓ⟩` is a certain answer
to `(π, G)` over `D`, i.e. `D, π, ℓ ⊨ G(d̄)`. -/
def IsYes (p : Param) (I : Instance) : Prop :=
  I.db.OverEDB p.1.prog ∧
  I.tuple.length = p.1.goal.arity ∧
  (∀ d ∈ I.tuple, I.db.InDomain d) ∧
  I.db.InTem I.time ∧
  Entails p.1.prog I.db I.time ⟨p.1.goal, I.tuple⟩

end Problem
