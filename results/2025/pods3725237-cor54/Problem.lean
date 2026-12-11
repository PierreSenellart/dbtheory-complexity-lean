import Mathlib

/-!
# The minimization problem for UCRPQs

Input: a finite alphabet `𝔸`, a UCRPQ `Γ` over `𝔸`, and `k ∈ ℕ`.
Question: is there a UCRPQ `Δ` over `𝔸` whose every CRPQ has at most `k` atoms
such that `Γ ≡ Δ`?

Letters, variables and automaton states are natural numbers. Regular languages
are given by nondeterministic finite automata (NFAs).
-/

namespace Problem

/-- Length of the binary representation of a natural number (`0` has length `1`). -/
def binLen (n : ℕ) : ℕ := max (Nat.size n) 1

/-! ## Nondeterministic finite automata -/

/-- A nondeterministic finite automaton with states `0, …, numStates - 1`.
A transition `(p, a, q)` reads the letter `a` from state `p` to state `q`. -/
structure NFA where
  numStates : ℕ
  initial : List ℕ
  final : List ℕ
  trans : List (ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr

namespace NFA

/-- The automaton is well formed over the alphabet `alphabet`: all states mentioned are
below `numStates` and all transition letters belong to the alphabet. -/
def WellFormed (alphabet : Finset ℕ) (A : NFA) : Prop :=
  (∀ q ∈ A.initial, q < A.numStates) ∧
  (∀ q ∈ A.final, q < A.numStates) ∧
  (∀ t ∈ A.trans, t.1 < A.numStates ∧ t.2.1 ∈ alphabet ∧ t.2.2 < A.numStates)

/-- `Run A p w q`: the automaton can go from state `p` to state `q` reading the word `w`. -/
inductive Run (A : NFA) : ℕ → List ℕ → ℕ → Prop
  | nil (p : ℕ) : Run A p [] p
  | cons {p a q r : ℕ} {w : List ℕ} : (p, a, q) ∈ A.trans → Run A q w r → Run A p (a :: w) r

/-- The word `w` belongs to the language of the automaton. -/
def Accepts (A : NFA) (w : List ℕ) : Prop :=
  ∃ p ∈ A.initial, ∃ q ∈ A.final, A.Run p w q

/-- Size of the encoding of an automaton. -/
def size (A : NFA) : ℕ :=
  binLen A.numStates + (A.initial.map binLen).sum + (A.final.map binLen).sum +
    (A.trans.map fun t => binLen t.1 + binLen t.2.1 + binLen t.2.2).sum

end NFA

/-! ## CRPQs and UCRPQs -/

/-- A CRPQ atom `src —L→ tgt`, where `L` is the language of the automaton `lang`. -/
structure Atom where
  src : ℕ
  lang : NFA
  tgt : ℕ
  deriving DecidableEq, Repr

/-- A CRPQ: a tuple of output variables (repetitions allowed) together with a
conjunction of atoms. Its number of atoms is `atoms.length`. -/
structure CRPQ where
  outputs : List ℕ
  atoms : List Atom
  deriving DecidableEq, Repr

/-- A UCRPQ: a finite union of CRPQs (its disjuncts), all of output arity `arity`. -/
structure UCRPQ where
  arity : ℕ
  disjuncts : List CRPQ
  deriving DecidableEq, Repr

namespace CRPQ

/-- The variables of a CRPQ: its output variables and the variables of its atoms. -/
def vars (γ : CRPQ) : List ℕ :=
  γ.outputs ++ γ.atoms.flatMap fun at_ => [at_.src, at_.tgt]

theorem output_mem_vars (γ : CRPQ) {z : ℕ} (h : z ∈ γ.outputs) : z ∈ γ.vars :=
  List.mem_append_left _ h

theorem src_mem_vars (γ : CRPQ) {a : Atom} (h : a ∈ γ.atoms) : a.src ∈ γ.vars :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨a, h, by simp⟩)

theorem tgt_mem_vars (γ : CRPQ) {a : Atom} (h : a ∈ γ.atoms) : a.tgt ∈ γ.vars :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨a, h, by simp⟩)

/-- Size of the encoding of a CRPQ. -/
def size (γ : CRPQ) : ℕ :=
  1 + (γ.outputs.map binLen).sum +
    (γ.atoms.map fun a => binLen a.src + a.lang.size + binLen a.tgt).sum

/-- The CRPQ is over the alphabet `alphabet` and has output arity `arity`. -/
def WellFormed (alphabet : Finset ℕ) (arity : ℕ) (γ : CRPQ) : Prop :=
  γ.outputs.length = arity ∧ ∀ a ∈ γ.atoms, a.lang.WellFormed alphabet

end CRPQ

/-! ## Graph databases and semantics -/

/-- A (finite) graph database over the alphabet `alphabet`: nodes `Fin numNodes` and
labelled edges `u —a→ v` with `a ∈ alphabet`. -/
structure GraphDB (alphabet : Finset ℕ) where
  numNodes : ℕ
  edge : Fin numNodes → ℕ → Fin numNodes → Prop
  edge_label : ∀ u a v, edge u a v → a ∈ alphabet

namespace GraphDB

variable {alphabet : Finset ℕ}

/-- `Path G u w v`: there is a directed path from `u` to `v` labelled by the word `w`
(the empty path is labelled by the empty word). -/
inductive Path (G : GraphDB alphabet) : Fin G.numNodes → List ℕ → Fin G.numNodes → Prop
  | nil (u : Fin G.numNodes) : Path G u [] u
  | cons {u v w : Fin G.numNodes} {a : ℕ} {word : List ℕ} :
      G.edge u a v → Path G v word w → Path G u (a :: word) w

end GraphDB

/-- A tuple of nodes `u` satisfies the CRPQ `γ` on `G`: there is a mapping `f` from the
variables of `γ` to the nodes of `G` sending the output tuple onto `u`, such that for each
atom `x —L→ y` there is a path from `f x` to `f y` labelled by a word of `L`. -/
def CRPQ.Satisfies {alphabet : Finset ℕ} (γ : CRPQ) (G : GraphDB alphabet)
    (u : List (Fin G.numNodes)) : Prop :=
  ∃ f : {x : ℕ // x ∈ γ.vars} → Fin G.numNodes,
    γ.outputs.attach.map (fun z => f ⟨z.1, γ.output_mem_vars z.2⟩) = u ∧
    ∀ a (h : a ∈ γ.atoms), ∃ w : List ℕ, a.lang.Accepts w ∧
      G.Path (f ⟨a.src, γ.src_mem_vars h⟩) w (f ⟨a.tgt, γ.tgt_mem_vars h⟩)

/-- A tuple satisfies a UCRPQ when it satisfies one of its disjuncts. -/
def UCRPQ.Satisfies {alphabet : Finset ℕ} (Γ : UCRPQ) (G : GraphDB alphabet)
    (u : List (Fin G.numNodes)) : Prop :=
  ∃ γ ∈ Γ.disjuncts, γ.Satisfies G u

/-- The UCRPQ is over the alphabet `alphabet`, and all its disjuncts have its arity. -/
def UCRPQ.WellFormed (alphabet : Finset ℕ) (Γ : UCRPQ) : Prop :=
  ∀ γ ∈ Γ.disjuncts, γ.WellFormed alphabet Γ.arity

/-- Size of the encoding of a UCRPQ. -/
def UCRPQ.size (Γ : UCRPQ) : ℕ :=
  binLen Γ.arity + (Γ.disjuncts.map CRPQ.size).sum

/-- Equivalence `Γ ≡ Δ` of two UCRPQs of the same arity: on every graph database over
`alphabet`, they have the same evaluation. -/
def Equivalent (alphabet : Finset ℕ) (Γ Δ : UCRPQ) : Prop :=
  Γ.arity = Δ.arity ∧
    ∀ (G : GraphDB alphabet) (u : List (Fin G.numNodes)), Γ.Satisfies G u ↔ Δ.Satisfies G u

/-! ## The problem -/

/-- An instance: a finite alphabet, a UCRPQ, and a bound `k` on the number of atoms. -/
structure Instance where
  alphabet : Finset ℕ
  query : UCRPQ
  k : ℕ
  deriving DecidableEq

/-- Size of an instance: the alphabet is measured by the list of its letters, every number
by its binary length. -/
def size (I : Instance) : ℕ :=
  (∑ a ∈ I.alphabet, binLen a) + I.query.size + binLen I.k

/-- Yes-instances: the input UCRPQ `Γ` is a well-formed UCRPQ over `𝔸`, and there is a
UCRPQ `Δ` over `𝔸` whose every CRPQ has at most `k` atoms such that `Γ ≡ Δ`. -/
def IsYes (I : Instance) : Prop :=
  I.query.WellFormed I.alphabet ∧
    ∃ Δ : UCRPQ, Δ.WellFormed I.alphabet ∧ (∀ δ ∈ Δ.disjuncts, δ.atoms.length ≤ I.k) ∧
      Equivalent I.alphabet I.query Δ

end Problem
