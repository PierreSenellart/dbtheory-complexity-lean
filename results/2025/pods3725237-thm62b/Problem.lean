import Mathlib

/-!
# Equivalence of a four-variable Boolean CRPQ to a Boolean CRPQ with one atom

For a fixed finite alphabet `A`, the problem asks, given a Boolean conjunctive
regular path query (CRPQ) over `A` with only four variables, whether it is
equivalent to a Boolean CRPQ over `A` with (at most) a single atom
(Figueira, Morvan, Romero, "Minimizing Conjunctive Regular Path Queries",
Theorem 6.2, second sentence; this is the minimization problem for CRPQs with
the bound `k = 1`).

Regular languages are given by nondeterministic finite automata (NFA), as in
the paper's general assumptions (Section 2).
-/

namespace Problem

/-- The fixed part: the finite alphabet, given by its number of letters `p`;
the alphabet is `Fin p`. -/
abbrev Param : Type := ℕ

/-- An NFA given as finite data. States are natural numbers; a transition
`(s, a, t)` reads letter number `a` from state `s` to state `t`. -/
structure NFAData where
  /-- transitions `(source state, letter, target state)` -/
  trans : List (ℕ × ℕ × ℕ)
  /-- initial states -/
  init : List ℕ
  /-- final states -/
  final : List ℕ
  deriving DecidableEq

/-- A CRPQ atom `x —L→ y`: variables are natural numbers, the language `L`
is given by an NFA. -/
structure Atom where
  /-- source variable `x` -/
  src : ℕ
  /-- language `L` of the atom, given by an NFA -/
  lang : NFAData
  /-- target variable `y` -/
  tgt : ℕ
  deriving DecidableEq

/-- A Boolean CRPQ: a finite conjunction of atoms, with no output variable. -/
structure BoolCRPQ where
  /-- the atoms of the conjunction -/
  atoms : List Atom
  deriving DecidableEq

/-- The measured input: a Boolean CRPQ. -/
abbrev Instance : Type := BoolCRPQ

/-- Length of the binary representation of a natural number (at least one bit). -/
def bitLen (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of an NFA: one unit per list entry plus the binary lengths of all
numbers occurring in it. -/
def NFAData.size (M : NFAData) : ℕ :=
  (M.trans.map fun t => 1 + bitLen t.1 + bitLen t.2.1 + bitLen t.2.2).sum
    + (M.init.map fun s => 1 + bitLen s).sum
    + (M.final.map fun s => 1 + bitLen s).sum + 1

/-- Size of an atom. -/
def Atom.size (a : Atom) : ℕ := 1 + bitLen a.src + a.lang.size + bitLen a.tgt

/-- Size of an instance: the sum of the sizes of its atoms (plus one). -/
def size (q : Instance) : ℕ := (q.atoms.map Atom.size).sum + 1

/-- The language over the alphabet `Fin p` recognised by an NFA, through
Mathlib's `NFA`: letter `a : Fin p` is letter number `a.val`. -/
def NFAData.toNFA (p : ℕ) (M : NFAData) : NFA (Fin p) ℕ where
  step s a := {t | (s, a.val, t) ∈ M.trans}
  start := {s | s ∈ M.init}
  accept := {s | s ∈ M.final}

/-- The regular language denoted by an NFA over the alphabet `Fin p`. -/
def NFAData.lang (p : ℕ) (M : NFAData) : Language (Fin p) := (M.toNFA p).accepts

/-- A finite graph database over the alphabet `Fin p`: nodes `Fin n`, and a
finite set of labelled edges `(u, a, v)`. -/
structure GraphDB (p : ℕ) where
  /-- number of nodes -/
  n : ℕ
  /-- labelled directed edges -/
  edges : Finset (Fin n × Fin p × Fin n)

/-- `G.PathLabel u w v`: there is a directed path from `u` to `v` in `G`
labelled by the word `w` (the empty path is labelled by the empty word). -/
def GraphDB.PathLabel {p : ℕ} (G : GraphDB p) : Fin G.n → List (Fin p) → Fin G.n → Prop
  | u, [], v => u = v
  | u, a :: w, v => ∃ u' : Fin G.n, (u, a, u') ∈ G.edges ∧ G.PathLabel u' w v

/-- The set `vars(γ)` of variables occurring in a Boolean CRPQ. -/
def BoolCRPQ.vars (q : BoolCRPQ) : Finset ℕ :=
  (q.atoms.map Atom.src).toFinset ∪ (q.atoms.map Atom.tgt).toFinset

lemma BoolCRPQ.src_mem_vars {q : BoolCRPQ} {a : Atom} (h : a ∈ q.atoms) :
    a.src ∈ q.vars := by
  unfold BoolCRPQ.vars
  exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem h))

lemma BoolCRPQ.tgt_mem_vars {q : BoolCRPQ} {a : Atom} (h : a ∈ q.atoms) :
    a.tgt ∈ q.vars := by
  unfold BoolCRPQ.vars
  exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem h))

/-- A database `G` satisfies a Boolean CRPQ `q` if there is a mapping
`f : vars(q) → V(G)` such that, for every atom `x —L→ y` of `q`, there is a
path from `f x` to `f y` in `G` labelled by a word of `L`. -/
def Satisfies {p : ℕ} (G : GraphDB p) (q : BoolCRPQ) : Prop :=
  ∃ f : q.vars → Fin G.n, ∀ (a : Atom) (h : a ∈ q.atoms),
    ∃ w ∈ a.lang.lang p,
      G.PathLabel (f ⟨a.src, BoolCRPQ.src_mem_vars h⟩) w (f ⟨a.tgt, BoolCRPQ.tgt_mem_vars h⟩)

/-- Two Boolean CRPQs over the alphabet `Fin p` are equivalent if they are
satisfied by the same graph databases over `Fin p`. -/
def Equivalent (p : ℕ) (q q' : BoolCRPQ) : Prop :=
  ∀ G : GraphDB p, Satisfies G q ↔ Satisfies G q'

/-- All letters used in the NFAs of `q` belong to the alphabet `Fin p`. -/
def BoolCRPQ.OverAlphabet (p : ℕ) (q : BoolCRPQ) : Prop :=
  ∀ a ∈ q.atoms, ∀ t ∈ a.lang.trans, t.2.1 < p

/-- Yes-instances: `q` is a Boolean CRPQ over the alphabet `Fin p` with at most
four variables, and `q` is equivalent to some Boolean CRPQ over `Fin p` with at
most one atom. -/
def IsYes (p : Param) (q : Instance) : Prop :=
  q.OverAlphabet p ∧ q.vars.card ≤ 4 ∧
    ∃ δ : BoolCRPQ, δ.atoms.length ≤ 1 ∧ Equivalent p q δ

end Problem
