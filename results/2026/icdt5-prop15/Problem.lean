import Mathlib

/-!
# Entailment of filter formulas over arithmetic filter predicates

Hanisch and Krötzsch, "Rule Rewriting Revisited: A Fresh Look at Static Filtering for
Datalog and ASP" (ICDT 2026), Section 3 ("The logic of filters") and Proposition 15.

The set of filter predicates `F` consists exactly of
* the ternary predicate `␣ ≈ ␣ + ␣`, interpreted as `{⟨a, b, c⟩ ∈ ℕ³ | a = b + c}`,
* the ternary predicate `␣ ≈ ␣ · ␣`, interpreted as `{⟨a, b, c⟩ ∈ ℕ³ | a = b · c}`,
* for every `n ∈ ℕ`, the unary predicate `␣ ≈ n`, interpreted as `{n}`.

The decision problem: given an arity `k > 0` and filter formulas `F, G ∈ F_k`,
does `F ⊨ G` hold, i.e. `F^D ⊆ G^D`?
-/

namespace Problem

/-- The constants `C`. The paper's set of constants is countably infinite and contains the
natural numbers (`ℕ ⊆ C`); it may contain further, non-numeric constants (such as the
constants `a`, `b` used in the paper's examples). `num n` is the natural number `n`,
`other j` is the `j`-th non-numeric constant. -/
inductive Const : Type
  | num (n : ℕ)
  | other (j : ℕ)
  deriving DecidableEq

/-- Filter atoms for arity `k`: a filter predicate of `F` applied to positional markers.
Positional markers are written as natural numbers; for arity `k` the markers are
`1, …, k` (the paper's `N_k`). Markers may repeat within an atom.
* `add i j l`  is the atom `(␣ ≈ ␣ + ␣)(i, j, l)`, i.e. `i ≈ j + l`;
* `mul i j l`  is the atom `(␣ ≈ ␣ · ␣)(i, j, l)`, i.e. `i ≈ j · l`;
* `eqNat n i`  is the atom `(␣ ≈ n)(i)`, i.e. `i ≈ n`. -/
inductive FilterAtom : Type
  | add (i j l : ℕ)
  | mul (i j l : ℕ)
  | eqNat (n i : ℕ)
  deriving DecidableEq

/-- Filter formulas (grammar (7) of the paper):
`F_k ::= F[k] | ⊤ | ⊥ | (F_k ∧ F_k) | (F_k ∨ F_k)`. -/
inductive Formula : Type
  | atom (a : FilterAtom)
  | top
  | bot
  | and (F G : Formula)
  | or (F G : Formula)
  deriving DecidableEq

/-- A positional marker `m` is a marker of `N_k = {1, …, k}`. -/
def MarkerOk (k m : ℕ) : Prop := 1 ≤ m ∧ m ≤ k

/-- All positional markers of an atom lie in `N_k`. -/
def FilterAtom.WellFormed (k : ℕ) : FilterAtom → Prop
  | .add i j l => MarkerOk k i ∧ MarkerOk k j ∧ MarkerOk k l
  | .mul i j l => MarkerOk k i ∧ MarkerOk k j ∧ MarkerOk k l
  | .eqNat _ i => MarkerOk k i

/-- A formula belongs to `F_k`: all of its atoms are filter atoms for arity `k`. -/
def Formula.WellFormed (k : ℕ) : Formula → Prop
  | .atom a => a.WellFormed k
  | .top => True
  | .bot => True
  | .and F G => F.WellFormed k ∧ G.WellFormed k
  | .or F G => F.WellFormed k ∧ G.WellFormed k

/-- The value of positional marker `m` in a tuple `c ∈ C^k` (marker `m` denotes the
`m`-th component, counting from `1`); `none` if `m ∉ N_k`. -/
def markerVal {k : ℕ} (c : Fin k → Const) (m : ℕ) : Option Const :=
  if h : 1 ≤ m ∧ m ≤ k then some (c ⟨m - 1, by omega⟩) else none

/-- `c ∈ f^D` for a filter atom `f`: the tuple of components of `c` selected by the
markers of `f` belongs to the relation of the filter predicate in `D`. -/
def FilterAtom.Holds {k : ℕ} (c : Fin k → Const) : FilterAtom → Prop
  | .add i j l => ∃ a b d : ℕ, markerVal c i = some (.num a) ∧ markerVal c j = some (.num b) ∧
      markerVal c l = some (.num d) ∧ a = b + d
  | .mul i j l => ∃ a b d : ℕ, markerVal c i = some (.num a) ∧ markerVal c j = some (.num b) ∧
      markerVal c l = some (.num d) ∧ a = b * d
  | .eqNat n i => markerVal c i = some (.num n)

/-- `c ∈ F^D` for a filter formula `F`: `⊤^D = C^k`, `⊥^D = ∅`,
`(F ∧ G)^D = F^D ∩ G^D`, `(F ∨ G)^D = F^D ∪ G^D`. -/
def Formula.Holds {k : ℕ} (c : Fin k → Const) : Formula → Prop
  | .atom a => a.Holds c
  | .top => True
  | .bot => False
  | .and F G => F.Holds c ∧ G.Holds c
  | .or F G => F.Holds c ∨ G.Holds c

/-- Entailment `F ⊨ G` for `F, G ∈ F_k`: `F^D ⊆ G^D` as sets of tuples in `C^k`. -/
def Entails (k : ℕ) (F G : Formula) : Prop :=
  ∀ c : Fin k → Const, F.Holds c → G.Holds c

/-- An instance: an arity `k` and two filter formulas `F` and `G`. -/
structure Instance : Type where
  k : ℕ
  F : Formula
  G : Formula
  deriving DecidableEq

/-- Length of the binary representation of a natural number (at least one bit). -/
def bitLength (n : ℕ) : ℕ := max 1 n.size

/-- Size of a filter atom: one symbol for the predicate plus the binary lengths of its
markers and, for `␣ ≈ n`, of the constant `n`. -/
def FilterAtom.size : FilterAtom → ℕ
  | .add i j l => 1 + bitLength i + bitLength j + bitLength l
  | .mul i j l => 1 + bitLength i + bitLength j + bitLength l
  | .eqNat n i => 1 + bitLength n + bitLength i

/-- Size of a filter formula: number of connectives and constants `⊤`, `⊥`, plus the sizes
of its atoms. -/
def Formula.size : Formula → ℕ
  | .atom a => a.size
  | .top => 1
  | .bot => 1
  | .and F G => 1 + F.size + G.size
  | .or F G => 1 + F.size + G.size

/-- Size of an instance: binary length of `k` plus the sizes of both formulas. -/
def size (x : Instance) : ℕ := bitLength x.k + x.F.size + x.G.size

/-- Yes-instances: `k > 0`, `F, G ∈ F_k` (all markers lie in `{1, …, k}`), and `F ⊨ G`. -/
def IsYes (x : Instance) : Prop :=
  0 < x.k ∧ x.F.WellFormed x.k ∧ x.G.WellFormed x.k ∧ Entails x.k x.F x.G

end Problem
