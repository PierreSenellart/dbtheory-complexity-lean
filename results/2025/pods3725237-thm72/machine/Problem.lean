import Mathlib

/-!
# The variable-minimization problems for CRPQs and UCRPQs

Figueira, Morvan, Romero, *Minimizing Conjunctive Regular Path Queries*, Section 7
("Variable minimization"), Theorem 7.2.

  Variable-minimization problem for CRPQs (resp. for UCRPQs):
    Input:    A finite alphabet `A`, a CRPQ (resp. UCRPQ) `γ` over `A` and `k ∈ ℕ`.
    Question: Does there exist a CRPQ (resp. UCRPQ) `δ` over `A` with at most `k`
              variables (resp. whose every CRPQ has at most `k` variables) s.t. `γ ≡ δ`?

The fixed part (`Param`) is the class of queries (CRPQs or UCRPQs); the measured part
(`Instance`) is the alphabet, the query and the bound `k`.

Encoding conventions:
* the alphabet `A` of size `n` is `{0, …, n-1}`; letters are natural numbers;
* variables of queries are natural numbers;
* regular languages are given by nondeterministic finite automata (NFAs) whose
  states are natural numbers.
-/

namespace Problem

/-! ## Fixed part: the class of queries -/

/-- The class of queries the problem is about: CRPQs or unions of CRPQs. -/
inductive Param : Type
  | crpq
  | ucrpq
  deriving DecidableEq, Repr

/-! ## Regular languages, given by NFAs -/

/-- An NFA given explicitly by its list of transitions `(p, a, q)` (from state `p`, reading
letter `a`, to state `q`), its list of initial states and its list of final states. Its set
of states is the (finite) set of states occurring in these lists. -/
structure NFAData : Type where
  transitions : List (ℕ × ℕ × ℕ)
  initial : List ℕ
  final : List ℕ
  deriving DecidableEq, Repr

/-- The NFA (in Mathlib's sense) described by an `NFAData`. -/
def NFAData.toNFA (M : NFAData) : NFA ℕ ℕ where
  step p a := {q | (p, a, q) ∈ M.transitions}
  start := {q | q ∈ M.initial}
  accept := {q | q ∈ M.final}

/-- The regular language recognized by an `NFAData`. -/
def NFAData.language (M : NFAData) : Language ℕ := M.toNFA.accepts

/-- All letters used by the NFA belong to the alphabet `{0, …, n-1}`. -/
def NFAData.OverAlphabet (n : ℕ) (M : NFAData) : Prop :=
  ∀ t ∈ M.transitions, t.2.1 < n

/-! ## CRPQs and UCRPQs -/

/-- An atom `x —L→ y` of a CRPQ, with `L` given by an NFA. -/
structure Atom : Type where
  src : ℕ
  lang : NFAData
  tgt : ℕ
  deriving DecidableEq, Repr

/-- A CRPQ: a tuple `(z₁, …, zₙ)` of output variables (repetitions allowed) together with
a finite conjunction of atoms. -/
structure CRPQ : Type where
  output : List ℕ
  atoms : List Atom
  deriving DecidableEq, Repr

/-- `vars(γ)`: the set of variables occurring in `γ` (as output variables or in atoms). -/
def CRPQ.vars (γ : CRPQ) : Finset ℕ :=
  γ.output.toFinset ∪ (γ.atoms.map Atom.src).toFinset ∪ (γ.atoms.map Atom.tgt).toFinset

/-- `‖γ‖_var`: the number of variables of a CRPQ. -/
def CRPQ.numVars (γ : CRPQ) : ℕ := γ.vars.card

/-- The CRPQ is over the alphabet `{0, …, n-1}`: every language of an atom is over it. -/
def CRPQ.OverAlphabet (n : ℕ) (γ : CRPQ) : Prop :=
  ∀ a ∈ γ.atoms, a.lang.OverAlphabet n

theorem CRPQ.mem_vars_of_mem_output {γ : CRPQ} {z : ℕ} (h : z ∈ γ.output) :
    z ∈ γ.vars := by
  simp [CRPQ.vars, h]

theorem CRPQ.src_mem_vars {γ : CRPQ} {a : Atom} (h : a ∈ γ.atoms) : a.src ∈ γ.vars := by
  simp only [CRPQ.vars, Finset.mem_union, List.mem_toFinset, List.mem_map]
  exact Or.inl (Or.inr ⟨a, h, rfl⟩)

theorem CRPQ.tgt_mem_vars {γ : CRPQ} {a : Atom} (h : a ∈ γ.atoms) : a.tgt ∈ γ.vars := by
  simp only [CRPQ.vars, Finset.mem_union, List.mem_toFinset, List.mem_map]
  exact Or.inr ⟨a, h, rfl⟩

/-- A UCRPQ: a finite set (given as a list) of CRPQs, called disjuncts, all of whose
tuples of output variables have arity `arity`. -/
structure UCRPQ : Type where
  arity : ℕ
  disjuncts : List CRPQ
  deriving DecidableEq, Repr

/-- The UCRPQ is well formed and over the alphabet `{0, …, n-1}`: every disjunct has a
tuple of output variables of arity `Γ.arity` and is over the alphabet. -/
def UCRPQ.WellFormed (n : ℕ) (Γ : UCRPQ) : Prop :=
  ∀ γ ∈ Γ.disjuncts, γ.output.length = Γ.arity ∧ γ.OverAlphabet n

/-- The UCRPQ consisting of the single CRPQ `γ`. -/
def CRPQ.toUCRPQ (γ : CRPQ) : UCRPQ := ⟨γ.output.length, [γ]⟩

/-! ## Graph databases and semantics -/

/-- `HasPath E u w v`: in the edge-labelled directed graph with labelled edges `E`, there is
a directed path from `u` to `v` labelled by the word `w` (the empty path is labelled `ε`). -/
inductive HasPath {V : Type} (E : V → ℕ → V → Prop) : V → List ℕ → V → Prop
  | nil (u : V) : HasPath E u [] u
  | cons (u : V) (a : ℕ) (v : V) (w : List ℕ) (x : V) :
      E u a v → HasPath E v w x → HasPath E u (a :: w) x

/-- A (finite) graph database over the alphabet `{0, …, n-1}`, with vertex set `Fin m`
and labelled edges `E ⊆ V × A × V`. -/
def IsGraphDB (n m : ℕ) (E : Fin m → ℕ → Fin m → Prop) : Prop :=
  ∀ u a v, E u a v → a < n

/-- The tuple of nodes `u` satisfies the CRPQ `γ` on the graph database with edges `E`:
there is a mapping `f : vars(γ) → V` sending the output tuple of `γ` to `u` and such that,
for every atom `x —L→ y`, there is a path from `f x` to `f y` labelled by a word of `L`. -/
def CRPQ.Satisfies (γ : CRPQ) {V : Type} (E : V → ℕ → V → Prop) (u : List V) : Prop :=
  ∃ f : γ.vars → V,
    u = γ.output.attach.map (fun z => f ⟨z.1, CRPQ.mem_vars_of_mem_output z.2⟩) ∧
    ∀ (a : Atom) (ha : a ∈ γ.atoms), ∃ w ∈ a.lang.language,
      HasPath E (f ⟨a.src, CRPQ.src_mem_vars ha⟩) w (f ⟨a.tgt, CRPQ.tgt_mem_vars ha⟩)

/-- The tuple `u` satisfies the UCRPQ `Γ` on the graph database: it satisfies one of its
disjuncts (the evaluation of a union is the union of the evaluations). -/
def UCRPQ.Satisfies (Γ : UCRPQ) {V : Type} (E : V → ℕ → V → Prop) (u : List V) : Prop :=
  ∃ γ ∈ Γ.disjuncts, γ.Satisfies E u

/-- Equivalence `Γ ≡ Δ` of two UCRPQs over the alphabet `{0, …, n-1}`: they have the same
arity and, on every graph database over the alphabet, the same tuples of nodes of that
arity satisfy them. -/
def UCRPQ.Equiv (n : ℕ) (Γ Δ : UCRPQ) : Prop :=
  Γ.arity = Δ.arity ∧
    ∀ (m : ℕ) (E : Fin m → ℕ → Fin m → Prop), IsGraphDB n m E →
      ∀ u : List (Fin m), u.length = Γ.arity → (Γ.Satisfies E u ↔ Δ.Satisfies E u)

/-! ## Instances, size, and yes-instances -/

/-- An instance: a finite alphabet `{0, …, alphabetSize-1}`, a query (a UCRPQ; for the CRPQ
problem it must consist of exactly one CRPQ), and the bound `k`. -/
structure Instance : Type where
  alphabetSize : ℕ
  query : UCRPQ
  bound : ℕ
  deriving DecidableEq, Repr

/-- Length of the binary representation of a natural number (at least one bit). -/
def bitLen (x : ℕ) : ℕ := Nat.size x + 1

/-- Size of the encoding of an NFA: its transitions and its lists of initial and final
states, each number in binary. -/
def NFAData.size (M : NFAData) : ℕ :=
  (M.transitions.map (fun t => bitLen t.1 + bitLen t.2.1 + bitLen t.2.2)).sum +
    (M.initial.map bitLen).sum + (M.final.map bitLen).sum + 1

/-- Size of the encoding of an atom. -/
def Atom.size (a : Atom) : ℕ := bitLen a.src + a.lang.size + bitLen a.tgt

/-- Size of the encoding of a CRPQ. -/
def CRPQ.size (γ : CRPQ) : ℕ :=
  (γ.output.map bitLen).sum + (γ.atoms.map Atom.size).sum + 1

/-- Size of the encoding of a UCRPQ. -/
def UCRPQ.size (Γ : UCRPQ) : ℕ :=
  bitLen Γ.arity + (Γ.disjuncts.map CRPQ.size).sum + 1

/-- Size of an instance: the alphabet counts for its number of letters, the query for the
size of its encoding, and the bound `k` for its binary length. -/
def size (I : Instance) : ℕ :=
  I.alphabetSize + I.query.size + bitLen I.bound

/-- Yes-instances of the variable-minimization problem for the given class of queries.

* CRPQs: the input query is a single CRPQ `γ` over `A`, and there is a CRPQ `δ` over `A`
  with at most `k` variables such that `γ ≡ δ`.
* UCRPQs: the input query is a UCRPQ `Γ` over `A`, and there is a UCRPQ `Δ` over `A`
  whose every CRPQ has at most `k` variables such that `Γ ≡ Δ`. -/
def IsYes : Param → Instance → Prop
  | .crpq, I =>
      I.query.disjuncts.length = 1 ∧ I.query.WellFormed I.alphabetSize ∧
        ∃ δ : CRPQ, δ.OverAlphabet I.alphabetSize ∧ δ.numVars ≤ I.bound ∧
          UCRPQ.Equiv I.alphabetSize I.query δ.toUCRPQ
  | .ucrpq, I =>
      I.query.WellFormed I.alphabetSize ∧
        ∃ Δ : UCRPQ, Δ.WellFormed I.alphabetSize ∧ (∀ δ ∈ Δ.disjuncts, δ.numVars ≤ I.bound) ∧
          UCRPQ.Equiv I.alphabetSize I.query Δ

end Problem
