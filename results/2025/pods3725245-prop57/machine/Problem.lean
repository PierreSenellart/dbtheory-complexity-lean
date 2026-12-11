import Mathlib

/-!
# The problems `RES_set(L)` for languages `L` with a neutral letter and non-local `reduce(L)`

Formalization of the family of decision problems of the hardness part of Proposition 5.7 of
"Resilience for Regular Path Queries: Towards a Complexity Classification" (PODS 2025)
(Proposition 5.8 in the full version, where `reduce(L)` is written `IF(L)`).

For a fixed language `L` over a finite alphabet `Σ` such that `L` has a neutral letter and
`reduce(L)` is not local, the problem `RES_set(L)` asks: given a (set) graph database `D` and
`k ∈ ℕ`, is `RES_set(Q_L, D) ≤ k`, i.e., is there a set of at most `k` facts of `D` whose removal
leaves no `L`-walk in `D`?
-/

namespace Problem

/-! ## Formal languages -/

/-- `τ` is a strict infix of `β`: `β = δ τ γ` with `δ γ ≠ ε`. -/
def IsStrictInfix {σ : Type} (τ β : List σ) : Prop :=
  ∃ δ γ : List σ, β = δ ++ τ ++ γ ∧ δ ++ γ ≠ []

/-- The reduced language (infix-free sublanguage)
`reduce(L) = {α ∈ L | no strict infix of α is in L}`. -/
def reduce {σ : Type} (L : Set (List σ)) : Set (List σ) :=
  {α | α ∈ L ∧ ¬ ∃ τ ∈ L, IsStrictInfix τ α}

/-- The letter `e` is neutral for `L`: for all words `α, β`, `αβ ∈ L ↔ αeβ ∈ L`. -/
def IsNeutral {σ : Type} (L : Set (List σ)) (e : σ) : Prop :=
  ∀ α β : List σ, α ++ β ∈ L ↔ α ++ [e] ++ β ∈ L

/-- Run of a (partial) deterministic automaton with states `Fin m` over the alphabet `Fin n`:
`δ s a = some t` means that `(s, a, t)` is the unique `a`-transition leaving `s`, and
`δ s a = none` that there is none. The result is the state reached after reading the word,
or `none` if the run gets stuck. -/
def dfaRun {m n : ℕ} (δ : Fin m → Fin n → Option (Fin m)) : Fin m → List (Fin n) → Option (Fin m)
  | s, [] => some s
  | s, a :: α => (δ s a).bind (fun t => dfaRun δ t α)

/-- A language `L` over the alphabet `Fin n` is local (Definition 3.1): it is recognized by a
local DFA, i.e., a DFA (finite set of states, exactly one initial state, a set of final states,
at most one transition per state and letter) in which, for every letter `a`, all
`a`-transitions have the same target state. -/
def IsLocal {n : ℕ} (L : Set (List (Fin n))) : Prop :=
  ∃ (m : ℕ) (init : Fin m) (final : Finset (Fin m)) (δ : Fin m → Fin n → Option (Fin m)),
    (∀ (s s' : Fin m) (a : Fin n) (t t' : Fin m), δ s a = some t → δ s' a = some t' → t = t') ∧
    ∀ α : List (Fin n), α ∈ L ↔ ∃ f ∈ final, dfaRun δ init α = some f

/-! ## The fixed part of the input -/

/-- The fixed part: an alphabet `Σ = Fin n` and a language `L ⊆ Σ*` (not necessarily regular)
that has a neutral letter and such that `reduce(L)` is not local. -/
structure Param where
  /-- Size of the alphabet; letters are `0, …, n-1`. -/
  n : ℕ
  /-- The language. -/
  L : Set (List (Fin n))
  /-- `L` has a neutral letter. -/
  hasNeutral : ∃ e : Fin n, IsNeutral L e
  /-- `reduce(L)` is not local. -/
  notLocal : ¬ IsLocal (reduce L)

/-! ## Graph databases and regular path queries -/

/-- A graph database: a finite set of facts `(v, a, v')`, i.e., edges `v -a-> v'`, with nodes
named by natural numbers and the label `a` given by its index in the alphabet. -/
abbrev Database := Finset (ℕ × ℕ × ℕ)

/-- There is a walk in `D` starting at node `v` and labeled by the word `α` (letters given by
their indices). The empty word labels the empty walk. -/
def HasWalkFrom (D : Database) : ℕ → List ℕ → Prop
  | _, [] => True
  | v, a :: α => ∃ v' : ℕ, (v, a, v') ∈ D ∧ HasWalkFrom D v' α

/-- `D` contains an `α`-walk. -/
def HasWalk (D : Database) (α : List ℕ) : Prop :=
  ∃ v : ℕ, HasWalkFrom D v α

/-- The Boolean RPQ `Q_L`: `D ⊨ Q_L` iff `D` contains an `L`-walk. -/
def Satisfies {n : ℕ} (L : Set (List (Fin n))) (D : Database) : Prop :=
  ∃ α ∈ L, HasWalk D (α.map Fin.val)

/-! ## The measured part of the input -/

/-- An instance of `RES_set(L)`: a set graph database `D` and a bound `k`. -/
structure Instance where
  /-- The database `D`. -/
  db : Database
  /-- The threshold `k`. -/
  k : ℕ

/-- Length of the binary representation of a natural number (`0` has length `1`). -/
def bitLength (x : ℕ) : ℕ := max 1 (Nat.size x)

/-- Size of an instance: each fact `(v, a, v')` contributes `1` plus the binary lengths of
`v`, `a`, `v'`, and the threshold `k` contributes its binary length. -/
def size (I : Instance) : ℕ :=
  (∑ f ∈ I.db, (1 + bitLength f.1 + bitLength f.2.1 + bitLength f.2.2)) + bitLength I.k

/-! ## The decision problem -/

/-- `I` is a yes-instance of `RES_set(L)`: all labels of `D` are letters of the alphabet, and
`RES_set(Q_L, D) ≤ k`, i.e., there is a contingency set `D' ⊆ D` with `|D'| ≤ k` and
`D \ D' ⊭ Q_L`. (If no contingency set exists, the resilience is `+∞` and the instance is a
no-instance.) -/
def IsYes (P : Param) (I : Instance) : Prop :=
  (∀ f ∈ I.db, f.2.1 < P.n) ∧
  ∃ D' : Database, D' ⊆ I.db ∧ D'.card ≤ I.k ∧ ¬ Satisfies P.L (I.db \ D')

end Problem
