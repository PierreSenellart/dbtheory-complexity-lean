import Mathlib

/-!
# Non-redundancy of CRPQs / UCRPQs

The decision problems of Proposition 3.3 of "Minimizing Conjunctive Regular Path
Queries" (Figueira, Morvan, Romero): given a (U)CRPQ, is it non-redundant, i.e. is
there no atom whose removal yields an equivalent query?

The fixed part (`Param`) is the class of queries: CRPQs or UCRPQs.
The measured part (`Instance`) is a UCRPQ, encoded as a list of CRPQs whose regular
languages are given by NFAs. Variables, letters and NFA states are natural numbers.
-/

namespace Problem

/-! ## Syntax -/

/-- A nondeterministic finite automaton over the alphabet `ℕ`, with states in `ℕ`:
a list of initial states, a list of final states and a list of transitions
`(p, a, q)` meaning that reading the letter `a` in state `p` may lead to state `q`. -/
structure NFA where
  initial : List ℕ
  final : List ℕ
  trans : List (ℕ × ℕ × ℕ)
  deriving DecidableEq

/-- `NFA.Run A p w q`: the automaton `A` has a run from state `p` to state `q`
reading the word `w`. -/
def NFA.Run (A : NFA) : ℕ → List ℕ → ℕ → Prop
  | p, [], q => p = q
  | p, a :: w, q => ∃ p', (p, a, p') ∈ A.trans ∧ A.Run p' w q

/-- The language recognised by an NFA: words with a run from an initial state to a
final state. -/
def NFA.Accepts (A : NFA) (w : List ℕ) : Prop :=
  ∃ p ∈ A.initial, ∃ q ∈ A.final, A.Run p w q

/-- An atom `x —L→ y` of a CRPQ, the regular language `L` being given by an NFA. -/
structure Atom where
  src : ℕ
  lang : NFA
  tgt : ℕ
  deriving DecidableEq

/-- A CRPQ: a tuple of output variables (repetitions allowed) together with a
conjunction of atoms `⋀_{j=1}^m x_j —L_j→ y_j` (`m ≥ 0`). -/
structure CRPQ where
  outputs : List ℕ
  atoms : List Atom
  deriving DecidableEq

/-- The variables of a CRPQ: output variables and endpoints of atoms. -/
def CRPQ.vars (γ : CRPQ) : Set ℕ :=
  {z | z ∈ γ.outputs ∨ ∃ at_ ∈ γ.atoms, at_.src = z ∨ at_.tgt = z}

/-- A UCRPQ: a finite union of CRPQs (its disjuncts). -/
abbrev UCRPQ := List CRPQ

/-- A UCRPQ is well formed when the tuples of output variables of all its disjuncts
have the same arity. -/
def UCRPQ.WellFormed (Γ : UCRPQ) : Prop :=
  ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ.outputs.length = γ'.outputs.length

/-! ## Semantics -/

/-- A graph database: a finite set of nodes and a finite set of labelled edges
`(u, a, v)`, nodes and letters being natural numbers. -/
structure GraphDB where
  nodes : Finset ℕ
  edges : Finset (ℕ × ℕ × ℕ)

/-- A graph database is well formed when every edge joins two of its nodes. -/
def GraphDB.WellFormed (G : GraphDB) : Prop :=
  ∀ e ∈ G.edges, e.1 ∈ G.nodes ∧ e.2.2 ∈ G.nodes

/-- `G.Path u w v`: there is a directed path from `u` to `v` in `G` labelled by the
word `w` (the empty path, from `u` to `u`, being labelled by the empty word). -/
def GraphDB.Path (G : GraphDB) : ℕ → List ℕ → ℕ → Prop
  | u, [], v => u = v
  | u, a :: w, v => ∃ u', (u, a, u') ∈ G.edges ∧ G.Path u' w v

/-- A tuple of nodes `u` satisfies the CRPQ `γ` on `G` if there is a mapping `f` from
`vars γ` to the nodes of `G` sending the output tuple onto `u` and such that every
atom `x —L→ y` is witnessed by a path from `f x` to `f y` labelled by a word of `L`.
(The mapping is represented by a function `ℕ → ℕ` whose values outside `vars γ`
are irrelevant.) -/
def CRPQ.Satisfies (γ : CRPQ) (G : GraphDB) (u : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ,
    (∀ z ∈ γ.vars, f z ∈ G.nodes) ∧
    u = γ.outputs.map f ∧
    ∀ at_ ∈ γ.atoms, ∃ w, at_.lang.Accepts w ∧ G.Path (f at_.src) w (f at_.tgt)

/-- The evaluation of a union is the union of the evaluations of its disjuncts. -/
def UCRPQ.Satisfies (Γ : UCRPQ) (G : GraphDB) (u : List ℕ) : Prop :=
  ∃ γ ∈ Γ, γ.Satisfies G u

/-- Containment `Γ ⫅ Γ'`: on every graph database, every tuple satisfying `Γ`
satisfies `Γ'`. -/
def UCRPQ.Contained (Γ Γ' : UCRPQ) : Prop :=
  ∀ G : GraphDB, G.WellFormed → ∀ u : List ℕ, Γ.Satisfies G u → Γ'.Satisfies G u

/-- Equivalence `Γ ≡ Γ'`: containment in both directions. -/
def UCRPQ.Equivalent (Γ Γ' : UCRPQ) : Prop :=
  Γ.Contained Γ' ∧ Γ'.Contained Γ

/-! ## Redundancy -/

/-- The UCRPQ obtained from `Γ` by removing the `j`-th atom of its `i`-th disjunct
(output variables are kept). -/
def UCRPQ.removeAtom (Γ : UCRPQ) (i j : ℕ) : UCRPQ :=
  Γ.modify i (fun γ => { γ with atoms := γ.atoms.eraseIdx j })

/-- `Γ` has a redundant atom: an atom whose removal results in an equivalent query. -/
def UCRPQ.Redundant (Γ : UCRPQ) : Prop :=
  ∃ i, ∃ h : i < Γ.length, ∃ j < (Γ.get ⟨i, h⟩).atoms.length,
    (Γ.removeAtom i j).Equivalent Γ

/-- `Γ` is non-redundant: it has no redundant atom. -/
def UCRPQ.NonRedundant (Γ : UCRPQ) : Prop :=
  ¬ Γ.Redundant

/-! ## The problems -/

/-- The fixed part of the input: the class of queries considered. -/
inductive QueryClass where
  | crpq
  | ucrpq
  deriving DecidableEq

/-- The fixed part of the input. -/
abbrev Param : Type := QueryClass

/-- The measured part of the input: a UCRPQ (a list of disjuncts). For the class of
CRPQs, a valid input has exactly one disjunct. -/
abbrev Instance : Type := UCRPQ

/-- Length of the binary representation of a natural number (at least 1). -/
def bits (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of an NFA: one unit plus the binary lengths of all states and letters it lists. -/
def NFA.size (A : NFA) : ℕ :=
  1 + (A.initial.map bits).sum + (A.final.map bits).sum +
    (A.trans.map fun t => bits t.1 + bits t.2.1 + bits t.2.2).sum

/-- Size of an atom. -/
def Atom.size (a : Atom) : ℕ :=
  1 + bits a.src + a.lang.size + bits a.tgt

/-- Size of a CRPQ. -/
def CRPQ.size (γ : CRPQ) : ℕ :=
  1 + (γ.outputs.map bits).sum + (γ.atoms.map Atom.size).sum

/-- Size of an instance: the total size of its disjuncts, plus one. -/
def size (Γ : Instance) : ℕ :=
  1 + (Γ.map CRPQ.size).sum

/-- Yes-instances: well-formed queries of the given class that are non-redundant. -/
def IsYes : Param → Instance → Prop
  | .crpq, Γ => Γ.length = 1 ∧ Γ.NonRedundant
  | .ucrpq, Γ => Γ.WellFormed ∧ Γ.NonRedundant

end Problem
