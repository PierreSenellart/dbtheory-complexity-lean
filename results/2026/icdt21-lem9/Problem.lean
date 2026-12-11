import Mathlib

/-!
# Satisfiability of conditional conjunctive queries with equality (CCQ=)

Gottlob, Manna, Pieris, Ricioppo, "First-Order Rewritability of Rule-Based Ontology
Mediated Queries with Negation", ICDT 2026, Section 3 (definition of ccq=) and
Section 4.1 (satisfiability, Lemma 9).

A ccq= `Q` over a schema `S` is a first-order query `{ū | Φ}` with
`Φ = ∃v̄ (Φ₁(x̄) ∧ Φ₂(ȳ) ∧ ¬ ⋁ᵢ ∃z̄ᵢ Φ₃ⁱ(z̄ᵢ, w̄ᵢ))`, where `x̄ = fv(Φ) ∪ v̄`,
* `Φ₁(x̄)` is a non-empty conjunction of relational atoms `rel(Φ₁)` and equalities `eq(Φ₁)`
  over constants and variables of `x̄`;
* `Φ₂(ȳ)` is a (possibly empty) conjunction of inequalities over constants and `ȳ ⊆ x̄`;
* each `Φ₃ⁱ(z̄ᵢ, w̄ᵢ)` is a non-empty conjunction of atoms over constants and variables of
  `z̄ᵢ ∪ w̄ᵢ`, with `x̄ ∩ z̄ᵢ = ∅` and `w̄ᵢ ⊆ x̄`.

The query is satisfiable if there is a database `D` (a non-empty finite set of atoms over `S`
mentioning only constants) such that `Q(D) ≠ ∅`.
-/

namespace Problem

/-- A term of a query: a constant of `C` or a variable of `V`, each named by a natural
number (constants and variables are disjoint sorts). -/
inductive Term where
  | const (c : ℕ)
  | var (v : ℕ)
  deriving DecidableEq, Repr

/-- A relational atom `R(t₁, …, tₙ)` with constants and variables; `pred` names `R`. -/
structure Atom where
  pred : ℕ
  args : List Term
  deriving DecidableEq, Repr

/-- A ground atom (fact) `R(c₁, …, cₙ)` mentioning only constants. -/
structure Fact where
  pred : ℕ
  args : List ℕ
  deriving DecidableEq, Repr

/-- An instance: a ccq= `{ū | Φ}` together with the schema `S` it is over.
* `schema`: the schema `S`, as a list of pairs `(R, ar(R))`;
* `answer`: the answer tuple `ū`, a list of variables (repetitions allowed);
* `posAtoms`: the relational atoms `rel(Φ₁)` of `Φ₁`;
* `eqs`: the equalities `eq(Φ₁)` of `Φ₁`, each `t = t'` stored as `(t, t')`;
* `neqs`: the inequalities of `Φ₂`, each `t ≠ t'` stored as `(t, t')`;
* `negConj`: the conjunctions `Φ₃¹, …, Φ₃ⁿ` of the negated disjunction (`n ≥ 0`), each as
  a list of atoms.

The variables `x̄` of the positive part are the variables mentioned in `Φ₁`; the existential
variables `v̄` are those of `x̄` not in `ū`; for the `i`-th negated conjunction, `w̄ᵢ` are its
variables lying in `x̄` and `z̄ᵢ` (existentially quantified inside the negation) are its other
variables. -/
structure Instance where
  schema : List (ℕ × ℕ)
  answer : List ℕ
  posAtoms : List Atom
  eqs : List (Term × Term)
  neqs : List (Term × Term)
  negConj : List (List Atom)
  deriving DecidableEq, Repr

/-- Value of a term under an assignment `h` of constants to variables
(the identity on constants). -/
def Term.eval (h : ℕ → ℕ) : Term → ℕ
  | .const c => c
  | .var v => h v

/-- Image of an atom under an assignment of constants to variables. -/
def Atom.eval (h : ℕ → ℕ) (a : Atom) : Fact :=
  ⟨a.pred, a.args.map (Term.eval h)⟩

/-- The term `t` mentions the variable `v`. -/
def Term.HasVar (t : Term) (v : ℕ) : Prop := t = .var v

/-- `v` is a variable of `x̄`, i.e. it is mentioned in `Φ₁` (in a relational atom or in
an equality). -/
def Instance.PosVar (q : Instance) (v : ℕ) : Prop :=
  (∃ a ∈ q.posAtoms, Term.var v ∈ a.args) ∨
  (∃ e ∈ q.eqs, e.1.HasVar v ∨ e.2.HasVar v)

/-- The atom `R(t̄)` is an atom over the schema `S`: `R/n ∈ S` with `n = |t̄|`. -/
def Atom.OverSchema (S : List (ℕ × ℕ)) (a : Atom) : Prop :=
  (a.pred, a.args.length) ∈ S

/-- Syntactic well-formedness: `S` is a schema (each relation name has a single, positive
arity), the instance is a ccq= over `S` in the sense of the paper. -/
def Instance.WellFormed (q : Instance) : Prop :=
  -- `S` assigns a positive arity to each relation name, and a unique one
  (∀ p ∈ q.schema, 0 < p.2) ∧
  (∀ p ∈ q.schema, ∀ p' ∈ q.schema, p.1 = p'.1 → p.2 = p'.2) ∧
  -- all atoms are over `S`
  (∀ a ∈ q.posAtoms, a.OverSchema q.schema) ∧
  (∀ B ∈ q.negConj, ∀ a ∈ B, a.OverSchema q.schema) ∧
  -- `{ū | ∃v̄ Φ₁(x̄)}` is a cq with equality: at least one relational atom
  q.posAtoms ≠ [] ∧
  -- the answer variables are free variables of `Φ`, hence among `x̄`
  (∀ v ∈ q.answer, q.PosVar v) ∧
  -- `Φ₂(ȳ)` uses only constants and variables `ȳ ⊆ x̄`
  (∀ e ∈ q.neqs, ∀ v, (e.1.HasVar v ∨ e.2.HasVar v) → q.PosVar v) ∧
  -- each `Φ₃ⁱ` is a non-empty conjunction of atoms
  (∀ B ∈ q.negConj, B ≠ [])

/-- `D` is a database over the schema `S`: a non-empty finite set of atoms over `S`
that mention only constants. -/
def IsDatabase (S : List (ℕ × ℕ)) (D : Finset Fact) : Prop :=
  D.Nonempty ∧ ∀ f ∈ D, (f.pred, f.args.length) ∈ S

/-- The tuple of constants `c̄` belongs to the answer `Q(D)` of the ccq= `q` over the
database `D`: there is an assignment `h` of the variables of `x̄` to constants
(extended by the identity on constants) with `h(ū) = c̄` such that
(i) `h` maps every atom of `rel(Φ₁)` into `D`,
(ii) `h(t) = h(t')` for every equality `t = t'` of `eq(Φ₁)`,
(iii) `h(t) ≠ h(t')` for every inequality `t ≠ t'` of `Φ₂`, and
(iv) for every `i`, there is no homomorphism from `Φ₃ⁱ(z̄ᵢ, h(w̄ᵢ))` to `D`, i.e. no
assignment `g` that agrees with `h` on `x̄` and maps every atom of `Φ₃ⁱ` into `D`. -/
def IsAnswer (q : Instance) (D : Finset Fact) (c : List ℕ) : Prop :=
  ∃ h : ℕ → ℕ,
    q.answer.map h = c ∧
    (∀ a ∈ q.posAtoms, a.eval h ∈ D) ∧
    (∀ e ∈ q.eqs, e.1.eval h = e.2.eval h) ∧
    (∀ e ∈ q.neqs, e.1.eval h ≠ e.2.eval h) ∧
    (∀ B ∈ q.negConj, ¬ ∃ g : ℕ → ℕ,
        (∀ v, q.PosVar v → g v = h v) ∧ ∀ a ∈ B, a.eval g ∈ D)

/-- Yes-instances: well-formed ccq= queries that are satisfiable, i.e. there is a database
`D` over `S` with `Q(D) ≠ ∅`. -/
def IsYes (q : Instance) : Prop :=
  q.WellFormed ∧ ∃ D : Finset Fact, IsDatabase q.schema D ∧ ∃ c, IsAnswer q D c

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def numSize (n : ℕ) : ℕ := Nat.log2 n + 1

/-- Size of a term: one symbol plus the binary length of its name. -/
def termSize : Term → ℕ
  | .const c => 1 + numSize c
  | .var v => 1 + numSize v

/-- Size of an atom: one symbol, its relation name, and its argument terms. -/
def atomSize (a : Atom) : ℕ :=
  1 + numSize a.pred + (a.args.map termSize).sum

/-- Size of an (in)equality `t = t'` / `t ≠ t'`. -/
def pairSize (e : Term × Term) : ℕ :=
  1 + termSize e.1 + termSize e.2

/-- Size of an instance: total number of symbols of the schema and of the query, each
relation name, arity, constant and variable counted by the length of its binary
representation. -/
def size (q : Instance) : ℕ :=
  1 +
  (q.schema.map (fun p => 1 + numSize p.1 + numSize p.2)).sum +
  (q.answer.map (fun v => 1 + numSize v)).sum +
  (q.posAtoms.map atomSize).sum +
  (q.eqs.map pairSize).sum +
  (q.neqs.map pairSize).sum +
  (q.negConj.map (fun B => 1 + (B.map atomSize).sum)).sum

end Problem
