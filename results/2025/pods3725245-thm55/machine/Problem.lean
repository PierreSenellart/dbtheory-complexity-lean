import Mathlib

/-!
# The problems `RES_set(L)` for four-legged languages `L`

Amarilli, Gatterbauer, Makhija, Monet, "Resilience for Regular Path Queries: Towards a
Complexity Classification" (PODS 2025), Section 2 (problem statement) and Definition 5.3
(four-legged languages), as used in Theorem 5.5.

There is one decision problem per four-legged language `L`. Its input is a graph database `D`
on the alphabet of `L` together with a natural number `k`, and it asks whether
`RES_set(Q_L, D) ≤ k`, i.e. whether at most `k` facts can be removed from `D` so that no
`L`-walk remains.
-/

namespace Problem

/-! ## Words and languages -/

/-- The alphabet `Σ = Fin n` with `n` letters. Words are lists of letters. -/
abbrev Letter (n : ℕ) := Fin n

/-- `α` is a strict infix of `β`: `β = δ α γ` with `δ γ ≠ ε`. -/
def IsStrictInfix {σ : Type} (α β : List σ) : Prop :=
  ∃ δ γ : List σ, β = δ ++ α ++ γ ∧ δ ++ γ ≠ []

/-- A language is reduced (infix-free) if `L = reduce(L)`, i.e. no word of `L` has a strict
infix that is also in `L`. -/
def Reduced {σ : Type} (L : Set (List σ)) : Prop :=
  ∀ β ∈ L, ∀ α : List σ, IsStrictInfix α β → α ∉ L

/-- Definition 5.3 (Four-legged): `L` is reduced and there are a letter `x` (the body) and four
non-empty words `α, β, γ, δ` (the legs) with `αxβ ∈ L`, `γxδ ∈ L` but `αxδ ∉ L`. -/
def FourLegged {σ : Type} (L : Set (List σ)) : Prop :=
  Reduced L ∧
    ∃ (x : σ) (α β γ δ : List σ),
      α ≠ [] ∧ β ≠ [] ∧ γ ≠ [] ∧ δ ≠ [] ∧
      α ++ x :: β ∈ L ∧ γ ++ x :: δ ∈ L ∧ α ++ x :: δ ∉ L

/-- The fixed part: a finite alphabet `Fin alphabetSize` and an arbitrary (not necessarily
regular) language over it, which is four-legged. -/
structure Param where
  /-- Number of letters of the alphabet `Σ = Fin alphabetSize`. -/
  alphabetSize : ℕ
  /-- The language `L ⊆ Σ*`. -/
  lang : Set (List (Letter alphabetSize))
  /-- `L` is four-legged (Definition 5.3). -/
  fourLegged : FourLegged lang

/-! ## Graph databases and walks -/

/-- A fact `v →a→ v'` is encoded as the triple `(v, a, v')`: nodes are natural numbers and the
label `a` is the index of a letter of the alphabet. -/
abbrev Fact := ℕ × ℕ × ℕ

/-- The measured part: a (set) graph database `D`, given as a finite set of facts, and the
threshold `k ∈ ℕ`. -/
structure Instance where
  /-- The facts of the database `D`. -/
  facts : Finset Fact
  /-- The threshold `k`. -/
  k : ℕ

/-- Length of the binary representation of a natural number (at least one bit). -/
def binLength (m : ℕ) : ℕ := max 1 (Nat.size m)

/-- Size of an instance: total binary length of all facts (each fact contributes the binary
lengths of its two nodes and its label) plus the binary length of `k`. -/
def size (I : Instance) : ℕ :=
  (I.facts.sum fun f => binLength f.1 + binLength f.2.1 + binLength f.2.2) + binLength I.k

/-- `WalkFrom D u w`: there is a walk in `D` starting at node `u` and labeled by the word `w`
(letters given by their indices), i.e. a sequence of consecutive edges
`u = v₁ →a₁→ v₂, …, v_m →a_m→ v_{m+1}` in `D` with `w = a₁ ⋯ a_m`. -/
def WalkFrom (D : Finset Fact) : ℕ → List ℕ → Prop
  | _, [] => True
  | u, a :: w => ∃ v : ℕ, (u, a, v) ∈ D ∧ WalkFrom D v w

/-- `D` contains an `α`-walk (for `α = ε`, the empty walk always exists). -/
def HasWalk (D : Finset Fact) (w : List ℕ) : Prop :=
  ∃ u : ℕ, WalkFrom D u w

/-- The Boolean RPQ `Q_L`: `D ⊨ Q_L` iff `D` contains an `L`-walk. -/
def SatisfiesRPQ {n : ℕ} (L : Set (List (Letter n))) (D : Finset Fact) : Prop :=
  ∃ w ∈ L, HasWalk D (w.map Fin.val)

/-- `D` is a graph database on the alphabet `Fin n`: every label is a letter of the alphabet. -/
def OnAlphabet (n : ℕ) (D : Finset Fact) : Prop :=
  ∀ f ∈ D, f.2.1 < n

/-- `RES_set(Q_L, D) ≤ k`: there is a contingency set `D' ⊆ D` with `|D'| ≤ k` and
`D \ D' ⊭ Q_L` (if no contingency set exists, the resilience is `+∞` and this fails). -/
def ResilienceAtMost {n : ℕ} (L : Set (List (Letter n))) (D : Finset Fact) (k : ℕ) : Prop :=
  ∃ D' : Finset Fact, D' ⊆ D ∧ D'.card ≤ k ∧ ¬ SatisfiesRPQ L (D \ D')

/-- Yes-instances of `RES_set(L)`: the database is on the alphabet of `L` and
`RES_set(Q_L, D) ≤ k`. -/
def IsYes (P : Param) (I : Instance) : Prop :=
  OnAlphabet P.alphabetSize I.facts ∧ ResilienceAtMost P.lang I.facts I.k

end Problem
