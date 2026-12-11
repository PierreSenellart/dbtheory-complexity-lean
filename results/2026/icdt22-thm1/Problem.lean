import Mathlib

/-!
# Query determinacy for regular path queries and views under walk-based semantics

Formalization of the decision problem "Query determinacy under semantics X"
(Section 3 of N. Francis, *View-Based Query Determinacy for Walk-Based Semantics*,
ICDT 2026), for X ∈ {walk, trail, short}, with queries and views given by
deterministic automata (the setting of Theorem 1).

The semantics X is the fixed parameter; the alphabet, the view automata and the
query automaton form the instance.
-/

namespace Problem

/-! ## Fixed part: the semantics -/

/-- The three walk-based semantics of Section 2.3:
all-walks (`walk`), trail (`trail`) and shortest walk (`short`) semantics. -/
inductive Semantics : Type
  | walk
  | trail
  | short
  deriving DecidableEq, Repr

/-- The fixed part of the input: the semantics under which the query and the views
are evaluated. -/
def Param : Type := Semantics

/-! ## Automata (Definition 7) -/

/-- A finite automaton `(Σ, S, Δ, I, F)` over the alphabet `Σ = {0, …, k-1}` of the
instance. States are the natural numbers `0, …, numStates - 1`; a transition
`(q, a, p)` goes from state `q` to state `p` reading symbol `a`. -/
structure Automaton : Type where
  /-- `|S|`: the state set is `{0, …, numStates - 1}`. -/
  numStates : ℕ
  /-- The transition relation `Δ ⊆ S × Σ × S`. -/
  trans : Finset (ℕ × ℕ × ℕ)
  /-- The set of initial states `I ⊆ S`. -/
  initial : Finset ℕ
  /-- The set of final states `F ⊆ S`. -/
  final : Finset ℕ
  deriving DecidableEq

namespace Automaton

/-- The automaton only uses states of `S = {0, …, numStates - 1}` and symbols of
`Σ = {0, …, k - 1}`. -/
def WellFormed (k : ℕ) (A : Automaton) : Prop :=
  (∀ t ∈ A.trans, t.1 < A.numStates ∧ t.2.1 < k ∧ t.2.2 < A.numStates) ∧
  (∀ q ∈ A.initial, q < A.numStates) ∧
  (∀ q ∈ A.final, q < A.numStates)

/-- Determinism (Definition 7): `|I| ≤ 1` and `|Δ(q, a)| ≤ 1` for all `q, a`. -/
def Deterministic (A : Automaton) : Prop :=
  A.initial.card ≤ 1 ∧
  ∀ q a p p', (q, a, p) ∈ A.trans → (q, a, p') ∈ A.trans → p = p'

/-- `Δ(K, a) = ⋃_{q ∈ K} Δ(q, a)`. -/
def step (A : Automaton) (K : Set ℕ) (a : ℕ) : Set ℕ :=
  {p | ∃ q ∈ K, (q, a, p) ∈ A.trans}

/-- `Δ(I, w)`: the set of states reached from an initial state by reading `w`. -/
def reach (A : Automaton) (w : List ℕ) : Set ℕ :=
  w.foldl A.step {q | q ∈ A.initial}

/-- `w ∈ L(A)` iff `Δ(I, w) ∩ F ≠ ∅`. -/
def Accepts (A : Automaton) (w : List ℕ) : Prop :=
  ∃ p ∈ A.final, p ∈ A.reach w

end Automaton

/-! ## Instances -/

/-- The measured part of the input: an alphabet `Σ = {0, …, numSymbols - 1}`,
a regular path view `V = (V₁, …, Vₙ)` given by the list of its automata, and a
regular path query `Q` given by its automaton. -/
structure Instance : Type where
  /-- `|Σ|`: the alphabet is `{0, …, numSymbols - 1}`. -/
  numSymbols : ℕ
  /-- The automata defining the view queries `V₁, …, Vₙ`. -/
  view : List Automaton
  /-- The automaton defining the query `Q`. -/
  query : Automaton
  deriving DecidableEq

/-- Length of the binary representation of a natural number (at least one bit). -/
def bits (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of an automaton: number of states, plus the binary length of each entry of
each transition, initial state and final state. -/
def Automaton.size (A : Automaton) : ℕ :=
  A.numStates
    + A.trans.sum (fun t => bits t.1 + bits t.2.1 + bits t.2.2)
    + A.initial.sum bits
    + A.final.sum bits
    + 1

/-- Size of an instance: size of the alphabet plus the sizes of all automata. -/
def size (I : Instance) : ℕ :=
  I.numSymbols + (I.view.map Automaton.size).sum + I.query.size + 1

/-! ## Graph databases and walks (Definitions 4, 5, 6) -/

/-- A database (Definition 4) over the alphabet `{0, …, k-1}`. Vertex and edge
identifiers are natural numbers; `nodes` and `edges` are the finite sets `Node` and
`Edge`. Only the values of `src`, `tgt`, `lbl` on `edges` are relevant. -/
structure Database : Type where
  nodes : Finset ℕ
  edges : Finset ℕ
  src : ℕ → ℕ
  tgt : ℕ → ℕ
  lbl : ℕ → Finset ℕ

/-- `Src`, `Tgt : Edge → Node` and `Lbl : Edge → 2^Σ` with `Σ = {0, …, k-1}`. -/
def Database.WellFormed (k : ℕ) (D : Database) : Prop :=
  ∀ e ∈ D.edges, D.src e ∈ D.nodes ∧ D.tgt e ∈ D.nodes ∧ ∀ a ∈ D.lbl e, a < k

/-- A walk together with the data occurring along it (identifiers and labels), as
returned by a query: the walk `(x₀, e₀, x₁, …, e_{k-1}, x_k)` is represented by
`start = x₀` and `steps = [(e₀, Lbl(e₀), x₁), …, (e_{k-1}, Lbl(e_{k-1}), x_k)]`. -/
structure Walk : Type where
  start : ℕ
  steps : List (ℕ × Finset ℕ × ℕ)
  deriving DecidableEq

namespace Walk

/-- The steps starting at vertex `x` follow edges of `D` with the right source,
target and labels. -/
def StepsIn (D : Database) : ℕ → List (ℕ × Finset ℕ × ℕ) → Prop
  | _, [] => True
  | x, (e, L, y) :: rest =>
      e ∈ D.edges ∧ D.src e = x ∧ D.tgt e = y ∧ D.lbl e = L ∧ y ∈ D.nodes ∧
        StepsIn D y rest

/-- `π` is a walk in `D` (Definition 5), and the data it carries is that of `D`. -/
def IsIn (D : Database) (π : Walk) : Prop :=
  π.start ∈ D.nodes ∧ StepsIn D π.start π.steps

/-- Last vertex of a sequence of steps starting at `x`. -/
def lastFrom : ℕ → List (ℕ × Finset ℕ × ℕ) → ℕ
  | x, [] => x
  | _, (_, _, y) :: rest => lastFrom y rest

/-- `Src(π)`. -/
def src (π : Walk) : ℕ := π.start

/-- `Tgt(π)`. -/
def tgt (π : Walk) : ℕ := lastFrom π.start π.steps

/-- `Len(π)`. -/
def len (π : Walk) : ℕ := π.steps.length

/-- `w ∈ Lbl(π)`: `w = a₀ ⋯ a_{k-1}` with `aᵢ ∈ Lbl(eᵢ)` for all `i < k`. -/
def HasLabel (π : Walk) (w : List ℕ) : Prop :=
  List.Forall₂ (fun a s => a ∈ s.2.1) w π.steps

/-- `π` is a trail: it contains no repeated edge. -/
def IsTrail (π : Walk) : Prop :=
  (π.steps.map Prod.fst).Nodup

/-- `π` matches the RPQ defined by `A` (Definition 8): `Lbl(π) ∩ L(A) ≠ ∅`. -/
def Matches (A : Automaton) (π : Walk) : Prop :=
  ∃ w, π.HasLabel w ∧ A.Accepts w

end Walk

/-- `Match(Q, D)`: the walks of `D` that match the RPQ defined by `A`. -/
def matchSet (A : Automaton) (D : Database) : Set Walk :=
  {π | π.IsIn D ∧ π.Matches A}

/-- `Q^X(D)`: the answers to the RPQ defined by `A` on `D` under semantics `X`
(Section 2.3). Under shortest walk semantics, a matching walk is returned iff its
length is the minimum length `λ_{s,t}` of the matching walks with the same endpoints. -/
def answers : Semantics → Automaton → Database → Set Walk
  | .walk, A, D => matchSet A D
  | .trail, A, D => {π | π ∈ matchSet A D ∧ π.IsTrail}
  | .short, A, D =>
      {π | π ∈ matchSet A D ∧
        ∀ π' ∈ matchSet A D, π'.src = π.src → π'.tgt = π.tgt → π.len ≤ π'.len}

/-- `V ↠_X Q` (Definition 13): for all databases `D₁, D₂` over the alphabet
`{0, …, k-1}`, if `V_X(D₁) = V_X(D₂)` (componentwise, Definition 11) then
`Q_X(D₁) = Q_X(D₂)`. -/
def Determines (X : Semantics) (k : ℕ) (V : List Automaton) (Q : Automaton) : Prop :=
  ∀ D₁ D₂ : Database, D₁.WellFormed k → D₂.WellFormed k →
    (∀ A ∈ V, answers X A D₁ = answers X A D₂) →
    answers X Q D₁ = answers X Q D₂

/-- The instance is well formed: every automaton uses only its own states and the
symbols of the alphabet. -/
def Instance.WellFormed (I : Instance) : Prop :=
  (∀ A ∈ I.view, A.WellFormed I.numSymbols) ∧ I.query.WellFormed I.numSymbols

/-- All automata of the instance (view and query) are deterministic. -/
def Instance.Deterministic (I : Instance) : Prop :=
  (∀ A ∈ I.view, A.Deterministic) ∧ I.query.Deterministic

/-- Yes-instances of "Query determinacy under semantics X" with deterministic
automata: well-formed instances whose automata are all deterministic and whose view
determines the query under `X`. -/
def IsYes (X : Param) (I : Instance) : Prop :=
  I.WellFormed ∧ I.Deterministic ∧ Determines X I.numSymbols I.view I.query

end Problem
