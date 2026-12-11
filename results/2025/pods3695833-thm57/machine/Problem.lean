import Mathlib

/-!
# The decision variant of `DiversityExplicit[δ]` for monotone diversity functions
extending an ultrametric

Arenas et al., "Towards Tractability of the Diversity of Query Answers: Ultrametrics to
the Rescue" (PODS 2024), Section 2 (diversity setting, diversity problems) and
Definition 5.6 / Theorem 5.7 (Theorem 5.4 / Appendix C.3 of the full version).

The universe `𝒰` of possible solutions is a countably infinite set; it is represented
here by `ℕ`. Distances and diversities take values in `ℚ≥0`, as in the paper.
-/

namespace Problem

open Turing

/-- The universe `𝒰` of possible solutions (countably infinite). -/
abbrev U : Type := ℕ

/-- A metric `d : 𝒰 × 𝒰 → ℚ≥0` (paper, Section 2): `d(a,b) = 0` iff `a = b`,
symmetry, and the triangle inequality. -/
def IsMetric (d : U → U → ℚ≥0) : Prop :=
  (∀ a b, d a b = 0 ↔ a = b) ∧
  (∀ a b, d a b = d b a) ∧
  (∀ a b c, d a c ≤ d a b + d b c)

/-- An ultrametric (paper, Section 4): a metric satisfying the strong triangle
inequality `u(a,c) ≤ max {u(a,b), u(b,c)}`. -/
def IsUltrametric (u : U → U → ℚ≥0) : Prop :=
  IsMetric u ∧ ∀ a b c, u a c ≤ max (u a b) (u b c)

/-- A diversity function `δ : finite(𝒰) → ℚ≥0` extending the metric `d` (paper,
Section 2). `finite(𝒰)` is the set of non-empty finite subsets of `𝒰`; the value of
`δ` on `∅` is irrelevant and unconstrained. The conditions are:
* `δ(S) = 0` iff `|S| = 1`, for every `S ∈ finite(𝒰)`;
* `δ({a,b}) = d(a,b)`;
* closure under isomorphism: for every bijection `f : 𝒰 → 𝒰` with
  `d(a,b) = d(f(a),f(b))` for all `a, b`, `δ(S) = δ(f(S))` for every `S ∈ finite(𝒰)`. -/
def IsDiversityFunction (d : U → U → ℚ≥0) (δ : Finset U → ℚ≥0) : Prop :=
  (∀ S : Finset U, S.Nonempty → (δ S = 0 ↔ S.card = 1)) ∧
  (∀ a b : U, δ {a, b} = d a b) ∧
  (∀ f : U ≃ U, (∀ a b, d a b = d (f a) (f b)) →
    ∀ S : Finset U, S.Nonempty → δ S = δ (S.map f.toEmbedding))

/-- Monotonicity of a diversity function `δ` extending `d` (Definition 5.6): for every
`A = {a₁, …, a_ℓ}` and `A' = {a'₁, …, a'_ℓ}` (each listed without repetition) such that
`d(aᵢ, aⱼ) ≤ d(a'ᵢ, a'ⱼ)` for all `i, j ∈ {1, …, ℓ}`, we have `δ(A) ≤ δ(A')`. -/
def IsMonotone (d : U → U → ℚ≥0) (δ : Finset U → ℚ≥0) : Prop :=
  ∀ (ℓ : ℕ) (a a' : Fin ℓ → U), Function.Injective a → Function.Injective a' →
    (∀ i j, d (a i) (a j) ≤ d (a' i) (a' j)) →
    δ (Finset.univ.image a) ≤ δ (Finset.univ.image a')

/-! ### Efficient computability

Added by the experimenters on 2026-11-20 (see Problem.NOTES.md). -/

/-- The word of a finite set of natural numbers: its elements in increasing order, each
written in binary (least significant digit first) and followed by the end-of-item marker
`none`. -/
def setWord (S : Finset U) : List (Option Bool) :=
  ((S.sort (· ≤ ·)).map fun e => (Nat.bits e).map some ++ [none]).flatten

/-- The items of a word over `Option Bool`: the binary words terminated by the
end-of-item marker `none`. -/
def outputItems (w : List (Option Bool)) : List (List Bool) :=
  ((w.splitOn none).dropLast).map List.reduceOption

/-- The natural number written by a binary word, least significant digit first. -/
def natOfBits (l : List Bool) : ℕ :=
  l.foldr (fun b n => 2 * n + (if b then 1 else 0)) 0

/-- `δ` is efficiently computable (Theorem 5.7): a multi-stack Turing machine, on the word
of a non-empty finite set `S`, halts within a number of steps polynomial in the length of
that word, having output two items, a numerator and a denominator written in binary, whose
quotient is `δ(S)`. -/
def IsEfficientlyComputable (δ : Finset U → ℚ≥0) : Prop :=
  ∃ (M : TM2ComputableAux (Option Bool) (Option Bool)) (p : Polynomial ℕ),
    ∀ S : Finset U, S.Nonempty →
      ∃ out : List (M.tm.Γ M.tm.k₁),
        Nonempty (TM2OutputsInTime M.tm ((setWord S).map M.inputAlphabet.symm) (some out)
          (p.eval (setWord S).length)) ∧
        ∃ n d : List Bool, outputItems (out.map M.outputAlphabet) = [n, d] ∧
          natOfBits d ≠ 0 ∧ δ S = (natOfBits n : ℚ≥0) / (natOfBits d : ℚ≥0)

/-- The fixed part of the input: a diversity function `δ` together with the ultrametric
`u` it extends, restricted as in Theorem 5.7 to `δ` monotone, efficiently computable, and
extending an ultrametric. -/
structure Param : Type where
  /-- the ultrametric `u` over the universe -/
  u : U → U → ℚ≥0
  /-- the diversity function `δ` (relevant on non-empty finite sets only) -/
  δ : Finset U → ℚ≥0
  u_ultrametric : IsUltrametric u
  δ_diversity : IsDiversityFunction u δ
  δ_monotone : IsMonotone u δ
  δ_efficient : IsEfficientlyComputable δ

/-- The measured part of the input of the decision variant of `DiversityExplicit[δ]`:
a finite set `S ⊆ 𝒰`, an integer `k`, and a threshold `th = thNum / thDen ∈ ℚ≥0`. -/
structure Instance : Type where
  /-- the finite set `S ⊆ 𝒰` -/
  S : Finset ℕ
  /-- the size `k` of the subset to select -/
  k : ℕ
  /-- numerator of the threshold `th` -/
  thNum : ℕ
  /-- denominator of the threshold `th` -/
  thDen : ℕ

/-- Size of an instance: each element of `S` and each of `k`, `thNum`, `thDen` is
counted by the length of its binary representation (plus one, so that `0` and the
separators are counted). -/
def size (x : Instance) : ℕ :=
  (x.S.sum fun e => Nat.size e + 1) + (Nat.size x.k + 1) +
    (Nat.size x.thNum + 1) + (Nat.size x.thDen + 1)

/-- Yes-instances of the decision variant of `DiversityExplicit[δ]`: `k > 1`, the
threshold is a well-formed non-negative rational (`thDen ≠ 0`), and there is a set
`S' ⊆ S` with `|S'| = k` and `δ(S') ≥ th`. -/
def IsYes (p : Param) (x : Instance) : Prop :=
  1 < x.k ∧ x.thDen ≠ 0 ∧
    ∃ S' : Finset ℕ, S' ⊆ x.S ∧ S'.card = x.k ∧
      ((x.thNum : ℚ≥0) / (x.thDen : ℚ≥0)) ≤ p.δ S'

end Problem
