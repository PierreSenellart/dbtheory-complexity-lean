import Mathlib

/-!
# The minimization problem for CRPQs

Formalization of the decision problem

  *Minimization problem for CRPQs*
  Input: a finite alphabet `A`, a CRPQ `γ` over `A` and `k ∈ ℕ`.
  Question: is there a CRPQ `δ` over `A` with at most `k` atoms such that `γ ≡ δ`?

from Figueira, Morvan, Romero, "Minimizing Conjunctive Regular Path Queries"
(Section 1 and Section 2). The alphabet `A` is `{0, …, numLetters - 1}`, regular
languages are given by NFAs, variables are natural numbers.
-/

namespace Problem

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def binLen (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- A nondeterministic finite automaton, given as finite data. Its states are
`0, …, numStates - 1`; letters are natural numbers; `trans` is the list of
transitions `(p, a, q)`, meaning that reading letter `a` in state `p` may lead to
state `q`. -/
structure NFA where
  numStates : ℕ
  initial : List ℕ
  final : List ℕ
  trans : List (ℕ × ℕ × ℕ)

namespace NFA

/-- The NFA is a well-formed NFA over the alphabet `{0, …, numLetters - 1}`: every
state it mentions is `< numStates` and every letter it mentions is `< numLetters`. -/
def WellFormed (numLetters : ℕ) (M : NFA) : Prop :=
  (∀ p ∈ M.initial, p < M.numStates) ∧
  (∀ p ∈ M.final, p < M.numStates) ∧
  (∀ t ∈ M.trans, t.1 < M.numStates ∧ t.2.1 < numLetters ∧ t.2.2 < M.numStates)

/-- `M.Run p w q`: there is a run of `M` from state `p` to state `q` reading the
word `w`. -/
def Run (M : NFA) : ℕ → List ℕ → ℕ → Prop
  | p, [], q => p = q
  | p, a :: w, q => ∃ r, (p, a, r) ∈ M.trans ∧ M.Run r w q

/-- The word `w` belongs to the language recognized by `M`. -/
def Accepts (M : NFA) (w : List ℕ) : Prop :=
  ∃ p ∈ M.initial, ∃ q ∈ M.final, M.Run p w q

/-- Size of an NFA: number of states plus the binary sizes of the listed initial
states, final states and transitions. -/
def size (M : NFA) : ℕ :=
  M.numStates + (M.initial.map binLen).sum + (M.final.map binLen).sum +
    (M.trans.map fun t => binLen t.1 + binLen t.2.1 + binLen t.2.2).sum

end NFA

/-- A finite graph database over the alphabet `{0, …, numLetters - 1}`: a finite
set of nodes `V` and a set of labelled edges `E u a v` (an edge from `u` to `v`
labelled `a`), every label being a letter of the alphabet. -/
structure GraphDB (numLetters : ℕ) where
  V : Type
  [fin : Finite V]
  E : V → ℕ → V → Prop
  label_lt : ∀ u a v, E u a v → a < numLetters

namespace GraphDB

variable {n : ℕ}

/-- `G.Path u w v`: there is a directed path in `G` from `u` to `v` labelled by the
word `w` (the empty path, from `u` to `u`, is labelled by the empty word). -/
def Path (G : GraphDB n) : G.V → List ℕ → G.V → Prop
  | u, [], v => u = v
  | u, a :: w, v => ∃ t, G.E u a t ∧ G.Path t w v

end GraphDB

/-- An atom `x —L→ y` of a CRPQ: source variable, NFA for the language `L`,
target variable. -/
structure Atom where
  src : ℕ
  lang : NFA
  tgt : ℕ

/-- A conjunctive regular path query: a tuple of output variables (repetitions
allowed) and a finite conjunction of atoms (possibly none). All other variables
are existentially quantified. -/
structure CRPQ where
  outputs : List ℕ
  atoms : List Atom

namespace CRPQ

/-- The CRPQ is over the alphabet `{0, …, numLetters - 1}`: all its NFAs are
well-formed NFAs over this alphabet. -/
def WellFormed (numLetters : ℕ) (γ : CRPQ) : Prop :=
  ∀ at_ ∈ γ.atoms, at_.lang.WellFormed numLetters

/-- Number of atoms `‖γ‖_at`. -/
def numAtoms (γ : CRPQ) : ℕ := γ.atoms.length

/-- The tuple `u` of nodes of `G` satisfies `γ` on `G`: there is a mapping `f`
from the variables of `γ` to nodes of `G` (encoded as a partial map `ℕ → Option V`,
defined at least on all variables of `γ`) sending the `i`-th output variable to
the `i`-th component of `u`, and such that for every atom `x —L→ y` there is a
path from `f x` to `f y` labelled by a word of `L`. -/
def Satisfies {n : ℕ} (G : GraphDB n) (γ : CRPQ) (u : List G.V) : Prop :=
  ∃ f : ℕ → Option G.V,
    List.Forall₂ (fun z v => f z = some v) γ.outputs u ∧
    ∀ at_ ∈ γ.atoms, ∃ a b : G.V, f at_.src = some a ∧ f at_.tgt = some b ∧
      ∃ w : List ℕ, at_.lang.Accepts w ∧ G.Path a w b

/-- Containment `γ ⫅ δ` of CRPQs over the alphabet `{0, …, numLetters - 1}`
(with output tuples of the same arity): on every graph database, every tuple
satisfying `γ` satisfies `δ`. -/
def ContainedIn (numLetters : ℕ) (γ δ : CRPQ) : Prop :=
  γ.outputs.length = δ.outputs.length ∧
  ∀ (G : GraphDB numLetters) (u : List G.V), γ.Satisfies G u → δ.Satisfies G u

/-- Equivalence `γ ≡ δ`: containment in both directions. -/
def Equiv (numLetters : ℕ) (γ δ : CRPQ) : Prop :=
  ContainedIn numLetters γ δ ∧ ContainedIn numLetters δ γ

/-- Size of a CRPQ: binary sizes of the output variables, plus, for each atom, the
binary sizes of its two variables and the size of its NFA. -/
def size (γ : CRPQ) : ℕ :=
  1 + (γ.outputs.map binLen).sum +
    (γ.atoms.map fun at_ => binLen at_.src + at_.lang.size + binLen at_.tgt).sum

end CRPQ

/-- An instance of the minimization problem for CRPQs: a finite alphabet
`A = {0, …, numLetters - 1}`, a CRPQ `query` over `A`, and a bound `k`. -/
structure Instance where
  numLetters : ℕ
  query : CRPQ
  k : ℕ

/-- Size of an instance: the number of letters of the alphabet, the size of the
query, and the binary length of `k`. -/
def size (I : Instance) : ℕ :=
  I.numLetters + I.query.size + binLen I.k

/-- Yes-instances: the input query is a CRPQ over the alphabet, and there is a CRPQ
`δ` over the same alphabet with at most `k` atoms that is equivalent to it. -/
def IsYes (I : Instance) : Prop :=
  I.query.WellFormed I.numLetters ∧
  ∃ δ : CRPQ, δ.WellFormed I.numLetters ∧ δ.numAtoms ≤ I.k ∧
    CRPQ.Equiv I.numLetters I.query δ

end Problem
