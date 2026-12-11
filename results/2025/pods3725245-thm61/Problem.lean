import Mathlib

/-!
# The problems `RES_set(L)` for reduced finite languages with a repeated letter

Letters, and nodes of graph databases, are natural numbers. A word is a list of
letters, and a finite language is a finite set of words.
-/

namespace Problem

/-- A word `β` is a strict infix of a word `α` if `α = δ ++ β ++ γ` with `δ ++ γ ≠ ε`. -/
def IsStrictInfix (β α : List ℕ) : Prop :=
  ∃ δ γ : List ℕ, α = δ ++ β ++ γ ∧ δ ++ γ ≠ []

/-- A language is reduced (infix-free) if no word of it has a strict infix in it,
i.e., `L = reduce(L) = {α ∈ L | no strict infix of α is in L}`. -/
def IsReduced (L : Finset (List ℕ)) : Prop :=
  ∀ α ∈ L, ∀ β ∈ L, ¬ IsStrictInfix β α

/-- A word `α` has a repeated letter if `α = β a γ a δ` for some letter `a`
and words `β, γ, δ`. -/
def HasRepeatedLetter (α : List ℕ) : Prop :=
  ∃ (a : ℕ) (β γ δ : List ℕ), α = β ++ a :: γ ++ a :: δ

/-- The fixed part of the input: a finite alphabet `Σ` together with a finite language
`L ⊆ Σ*` that is reduced and contains a word with a repeated letter. -/
structure Param where
  /-- The alphabet `Σ`. -/
  alphabet : Finset ℕ
  /-- The finite language `L`. -/
  lang : Finset (List ℕ)
  /-- Every word of `L` is a word over `Σ`. -/
  lang_sub : ∀ α ∈ lang, ∀ a ∈ α, a ∈ alphabet
  /-- `L` is reduced (infix-free). -/
  reduced : IsReduced lang
  /-- `L` contains a word with a repeated letter. -/
  repeated : ∃ α ∈ lang, HasRepeatedLetter α

/-- A fact `v -a-> v'` of a graph database, written as the triple `(v, a, v')`
(tail, label, head). -/
abbrev Fact : Type := ℕ × ℕ × ℕ

/-- The measured part of the input: a (set) graph database `D`, given as a finite set
of facts, and a threshold `k ∈ ℕ`. -/
structure Instance where
  /-- The database `D ⊆ V × Σ × V`. -/
  db : Finset Fact
  /-- The threshold `k`. -/
  k : ℕ

/-- Length of the binary representation of a natural number (at least one bit). -/
def bits (n : ℕ) : ℕ := Nat.size n + 1

/-- Size of an instance: for every fact, the binary lengths of its tail, label and head,
plus the binary length of `k`. -/
def size (I : Instance) : ℕ :=
  (∑ f ∈ I.db, (bits f.1 + bits f.2.1 + bits f.2.2)) + bits I.k

/-- `WalkFrom D v α`: there is an `α`-walk in `D` starting at node `v`, i.e., a sequence
of consecutive edges `v = v₁ -a₁-> v₂, v₂ -a₂-> v₃, …, v_m -a_m-> v_{m+1}` of `D`
labeled by `α = a₁ ⋯ a_m`. -/
def WalkFrom (D : Finset Fact) : ℕ → List ℕ → Prop
  | _, [] => True
  | v, a :: α => ∃ w : ℕ, (v, a, w) ∈ D ∧ WalkFrom D w α

/-- `D` contains an `α`-walk (the empty word labels the empty walk, which always exists). -/
def HasWalk (D : Finset Fact) (α : List ℕ) : Prop :=
  ∃ v : ℕ, WalkFrom D v α

/-- The Boolean RPQ `Q_L`: `D ⊨ Q_L` iff `D` contains an `L`-walk. -/
def Satisfies (D : Finset Fact) (L : Finset (List ℕ)) : Prop :=
  ∃ α ∈ L, HasWalk D α

/-- `D'` is a contingency set of `D` for `Q_L`: `D' ⊆ D` and `D \ D' ⊭ Q_L`. -/
def IsContingencySet (L : Finset (List ℕ)) (D D' : Finset Fact) : Prop :=
  D' ⊆ D ∧ ¬ Satisfies (D \ D') L

/-- Yes-instances of `RES_set(L)`: the database `D` is a database on the alphabet `Σ`
(every fact label is in `Σ`), and `RES_set(Q_L, D) ≤ k`, i.e., there is a contingency set
`D'` of `D` for `Q_L` with `|D'| ≤ k` (if no contingency set exists, the resilience is
`+∞` and the instance is a no-instance). -/
def IsYes (P : Param) (I : Instance) : Prop :=
  (∀ f ∈ I.db, f.2.1 ∈ P.alphabet) ∧
  ∃ D' : Finset Fact, IsContingencySet P.lang I.db D' ∧ D'.card ≤ I.k

end Problem
