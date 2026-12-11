import Mathlib

/-!
# The CRPQ and UCRPQ minimization problems, restricted to input queries of path-width ≤ 1

Formalization of the decision problems of Corollary 6.4, item 1, of
"Minimizing Conjunctive Regular Path Queries" (Figueira, Morvan, Romero):

* Minimization problem for CRPQs.
  Input: a finite alphabet `A`, a CRPQ `γ` over `A` and `k ∈ ℕ`.
  Question: is there a CRPQ `δ` over `A` with at most `k` atoms such that `γ ≡ δ`?
* Minimization problem for UCRPQs.
  Input: a finite alphabet `A`, a UCRPQ `Γ` over `A` and `k ∈ ℕ`.
  Question: is there a UCRPQ `Δ` over `A` whose every CRPQ has at most `k` atoms such that
  `Γ ≡ Δ`?

Both restricted to input queries whose underlying multigraph has path-width at most `1`
(for a UCRPQ: every disjunct).

Letters of the alphabet and variables of queries are natural numbers. Regular languages
labelling atoms are given by regular expressions (Mathlib's `RegularExpression ℕ`).
-/

namespace Problem

/-! ## Syntax -/

/-- A CRPQ: a tuple of output variables `z₁, …, zₙ` (repetitions allowed) and a list of
atoms `x —L→ y`, each given as `(x, r, y)` where the regular expression `r` describes `L`. -/
structure CRPQ where
  outputs : List ℕ
  atoms : List (ℕ × RegularExpression ℕ × ℕ)

/-- The arity of a CRPQ: the length of its tuple of output variables. -/
def CRPQ.arity (γ : CRPQ) : ℕ := γ.outputs.length

/-- The number of atoms `‖γ‖_at` of a CRPQ. -/
def CRPQ.numAtoms (γ : CRPQ) : ℕ := γ.atoms.length

/-- The set `vars(γ)` of variables of a CRPQ: output variables and endpoints of atoms. -/
def CRPQ.vars (γ : CRPQ) : Finset ℕ :=
  (γ.outputs ++ γ.atoms.flatMap (fun a => [a.1, a.2.2])).toFinset

/-- The edges of the underlying multigraph `G_γ` of a CRPQ: one edge `(x, y)` per atom
`x —L→ y` (languages are forgotten). -/
def CRPQ.edges (γ : CRPQ) : List (ℕ × ℕ) :=
  γ.atoms.map (fun a => (a.1, a.2.2))

/-- A regular expression uses only letters of the alphabet `A`. -/
def RegexOver (A : Finset ℕ) : RegularExpression ℕ → Prop
  | .zero => True
  | .epsilon => True
  | .char a => a ∈ A
  | .plus r s => RegexOver A r ∧ RegexOver A s
  | .comp r s => RegexOver A r ∧ RegexOver A s
  | .star r => RegexOver A r

/-- A CRPQ is over the alphabet `A`: all its regular expressions use letters of `A` only. -/
def CRPQ.IsOver (A : Finset ℕ) (γ : CRPQ) : Prop :=
  ∀ a ∈ γ.atoms, RegexOver A a.2.1

/-! ## Path-width -/

/-- The (undirected) graph with vertex set `V` and edge list `E` has path-width at most `w`:
there is a path decomposition, i.e. a sequence of bags `B₀, …, B_{r-1} ⊆ V`, each of size at
most `w + 1`, such that every vertex lies in some bag, both endpoints of every edge lie in a
common bag, and for every vertex the bags containing it are consecutive. Orientation and
multiplicity of edges play no role. -/
def PathWidthAtMost (V : Finset ℕ) (E : List (ℕ × ℕ)) (w : ℕ) : Prop :=
  ∃ bags : List (Finset ℕ),
    (∀ B ∈ bags, B ⊆ V ∧ B.card ≤ w + 1) ∧
    (∀ v ∈ V, ∃ B ∈ bags, v ∈ B) ∧
    (∀ e ∈ E, ∃ B ∈ bags, e.1 ∈ B ∧ e.2 ∈ B) ∧
    (∀ (v i j k : ℕ), i ≤ j → j ≤ k → k < bags.length →
      v ∈ bags.getD i ∅ → v ∈ bags.getD k ∅ → v ∈ bags.getD j ∅)

/-- The path-width of a CRPQ (that of its underlying multigraph) is at most `w`. -/
def CRPQ.PathWidthAtMost (γ : CRPQ) (w : ℕ) : Prop :=
  Problem.PathWidthAtMost γ.vars γ.edges w

/-! ## Semantics -/

/-- A finite graph database: a finite set of nodes and a finite set of labelled edges
`(u, a, v)`, standing for `u —a→ v`. -/
structure GraphDB where
  nodes : Finset ℕ
  edges : Finset (ℕ × ℕ × ℕ)

/-- A graph database over the alphabet `A`: every edge joins nodes of the database and is
labelled by a letter of `A`. -/
def GraphDB.IsOver (A : Finset ℕ) (G : GraphDB) : Prop :=
  ∀ e ∈ G.edges, e.1 ∈ G.nodes ∧ e.2.1 ∈ A ∧ e.2.2 ∈ G.nodes

/-- `HasPath E p w q`: there is a directed path from `p` to `q` labelled by the word `w`
using edges of `E` (the empty path, labelled `ε`, goes from `p` to `p`). -/
def HasPath (E : Finset (ℕ × ℕ × ℕ)) : ℕ → List ℕ → ℕ → Prop
  | p, [], q => p = q
  | p, a :: w, q => ∃ r, (p, a, r) ∈ E ∧ HasPath E r w q

/-- A tuple `u` of nodes satisfies the CRPQ `γ` on `G`: there is a mapping `f` from
`vars(γ)` to the nodes of `G` with `f(zᵢ) = uᵢ` for every output variable, and such that for
every atom `x —L→ y` there is a path from `f(x)` to `f(y)` in `G` labelled by a word of `L`. -/
def CRPQ.Satisfies (γ : CRPQ) (G : GraphDB) (u : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ,
    (∀ x ∈ γ.vars, f x ∈ G.nodes) ∧
    γ.outputs.map f = u ∧
    ∀ a ∈ γ.atoms, ∃ w ∈ a.2.1.matches', HasPath G.edges (f a.1) w (f a.2.2)

/-- A UCRPQ is given by the list of its disjuncts. -/
abbrev UCRPQ := List CRPQ

/-- The evaluation of a UCRPQ is the union of the evaluations of its disjuncts. -/
def UCRPQ.Satisfies (Γ : UCRPQ) (G : GraphDB) (u : List ℕ) : Prop :=
  ∃ γ ∈ Γ, γ.Satisfies G u

/-- A list of CRPQs forms a UCRPQ: all disjuncts have the same arity. -/
def UCRPQ.SameArity (Γ : UCRPQ) : Prop :=
  ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ.arity = γ'.arity

/-- Containment `Γ ⫅ Γ'` over the alphabet `A`: for every graph database `G` over `A` and
every tuple `u`, if `u` satisfies `Γ` on `G` then it satisfies `Γ'` on `G`. -/
def UCRPQ.ContainedIn (A : Finset ℕ) (Γ Γ' : UCRPQ) : Prop :=
  ∀ G : GraphDB, G.IsOver A → ∀ u : List ℕ, Γ.Satisfies G u → Γ'.Satisfies G u

/-- Equivalence `Γ ≡ Γ'` over the alphabet `A`. -/
def UCRPQ.Equiv (A : Finset ℕ) (Γ Γ' : UCRPQ) : Prop :=
  Γ.ContainedIn A Γ' ∧ Γ'.ContainedIn A Γ

/-! ## The problems -/

/-- The fixed part: which minimization problem (for CRPQs, or for UCRPQs). -/
inductive Param : Type
  | crpq
  | ucrpq

/-- An instance: a finite alphabet `A`, the input query, given as a list of disjuncts (a
UCRPQ; for the CRPQ minimization problem it must consist of exactly one CRPQ), and the bound
`k`. -/
structure Instance : Type where
  alphabet : Finset ℕ
  query : List CRPQ
  bound : ℕ

/-- Binary length of a natural number, at least `1`. -/
def natSize (n : ℕ) : ℕ := Nat.size n + 1

/-- Size of a regular expression: number of nodes of its syntax tree, letters counted by the
length of their binary representation. -/
def regexSize : RegularExpression ℕ → ℕ
  | .zero => 1
  | .epsilon => 1
  | .char a => 1 + natSize a
  | .plus r s => 1 + regexSize r + regexSize s
  | .comp r s => 1 + regexSize r + regexSize s
  | .star r => 1 + regexSize r

/-- Size of a CRPQ: its output variables and its atoms, with variables in binary. -/
def crpqSize (γ : CRPQ) : ℕ :=
  1 + (γ.outputs.map natSize).sum +
    (γ.atoms.map (fun a => natSize a.1 + regexSize a.2.1 + natSize a.2.2)).sum

/-- Size of an instance: the alphabet (letters in binary), the query, and `k` in binary. -/
def size (I : Instance) : ℕ :=
  (I.alphabet.sum natSize) + (I.query.map crpqSize).sum + natSize I.bound

/-- Conditions on the input: every disjunct is a CRPQ over the alphabet and has path-width at
most `1`, and all disjuncts have the same arity. -/
def InputOK (I : Instance) : Prop :=
  (∀ γ ∈ I.query, γ.IsOver I.alphabet ∧ γ.PathWidthAtMost 1) ∧
  UCRPQ.SameArity I.query

/-- `Δ` is a candidate output for the instance `I`: a UCRPQ over the alphabet whose
disjuncts all have the arity of the input query and at most `k` atoms each. -/
def Candidate (I : Instance) (Δ : UCRPQ) : Prop :=
  UCRPQ.SameArity Δ ∧
  ∀ δ ∈ Δ, δ.IsOver I.alphabet ∧ δ.numAtoms ≤ I.bound ∧
    ∀ γ ∈ I.query, δ.arity = γ.arity

/-- Yes-instances.
* CRPQ minimization: the input is a single CRPQ `γ` (over `A`, of path-width ≤ 1), and there
  is a CRPQ `δ` over `A` with at most `k` atoms such that `γ ≡ δ`.
* UCRPQ minimization: the input is a UCRPQ `Γ` (over `A`, every disjunct of path-width ≤ 1),
  and there is a UCRPQ `Δ` over `A` whose every CRPQ has at most `k` atoms such that
  `Γ ≡ Δ`. -/
def IsYes : Param → Instance → Prop
  | .crpq, I =>
      InputOK I ∧ I.query.length = 1 ∧
      ∃ δ : CRPQ, Candidate I [δ] ∧ UCRPQ.Equiv I.alphabet I.query [δ]
  | .ucrpq, I =>
      InputOK I ∧
      ∃ Δ : UCRPQ, Candidate I Δ ∧ UCRPQ.Equiv I.alphabet I.query Δ

end Problem
