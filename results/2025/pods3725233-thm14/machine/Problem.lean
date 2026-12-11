import Mathlib

/-!
# The normal bound `DC[N_n]` of a collection of degree constraints (decision version)

Paper: Im, Moseley, Ngo, Pruhs, "Efficient Algorithms for Cardinality Estimation and
Conjunctive Query Evaluation With Simple Degree Constraints" (PODS 2025), Theorem 1.4.

Variables are `[n] = Fin n`. A degree constraint is a triple `(X, Y, c)` with `X ⊆ Y ⊆ [n]`
and `c ≥ 0`; a set function `h : 2^[n] → ℝ` satisfies it if `h(Y) - h(X) ≤ c`.
For `W ⊊ [n]`, the step function `s_W` is `s_W(X) = 0` if `X ⊆ W` and `1` otherwise.
A set function is *normal* if it is a non-negative linear combination of step functions.
The normal bound is `DC[N_n] = sup { h([n]) | h normal, h satisfies DC }`.

The decision problem: given `DC` and a threshold `B`, is `B ≤ DC[N_n]`?
-/

namespace Problem

/-- A degree constraint `(X, Y, c)` over the variables `Fin n`, with the constant
`c = cNum / cDen` given as a fraction of natural numbers. -/
structure DegreeConstraint (n : ℕ) where
  X : Finset (Fin n)
  Y : Finset (Fin n)
  cNum : ℕ
  cDen : ℕ

/-- An instance: the number `n` of variables, a list `DC` of degree constraints over `Fin n`,
and a threshold `B = bNum / bDen`. -/
structure Instance where
  n : ℕ
  DC : List (DegreeConstraint n)
  bNum : ℕ
  bDen : ℕ

/-- The constant `c` of a degree constraint, as a real number. -/
noncomputable def DegreeConstraint.c {n : ℕ} (d : DegreeConstraint n) : ℝ :=
  (d.cNum : ℝ) / (d.cDen : ℝ)

/-- A degree constraint is well formed if `X ⊆ Y` and its denominator is nonzero. -/
def DegreeConstraint.WellFormed {n : ℕ} (d : DegreeConstraint n) : Prop :=
  d.X ⊆ d.Y ∧ d.cDen ≠ 0

/-- The step function `s_W(X) = 0` if `X ⊆ W`, and `1` otherwise. -/
noncomputable def stepFn {n : ℕ} (W X : Finset (Fin n)) : ℝ :=
  if X ⊆ W then 0 else 1

/-- A set function on `[n]` is normal if it is a non-negative linear combination of the step
functions `s_W`, `W ⊊ [n]`. -/
def IsNormal {n : ℕ} (h : Finset (Fin n) → ℝ) : Prop :=
  ∃ coef : Finset (Fin n) → ℝ, (∀ W, 0 ≤ coef W) ∧
    ∀ X, h X = ∑ W ∈ (Finset.univ : Finset (Finset (Fin n))).filter (· ≠ Finset.univ),
      coef W * stepFn W X

/-- `h` satisfies the degree constraint `(X, Y, c)`: `h(Y) - h(X) ≤ c`. -/
def SatisfiesDC {n : ℕ} (h : Finset (Fin n) → ℝ) (d : DegreeConstraint n) : Prop :=
  h d.Y - h d.X ≤ d.c

/-- The normal bound `DC[N_n] = sup { h([n]) | h ∈ N_n, h satisfies every constraint of DC }`,
as an extended real (it is `⊤` when the supremum is unbounded). -/
noncomputable def normalBound (n : ℕ) (DC : List (DegreeConstraint n)) : EReal :=
  sSup {x : EReal | ∃ h : Finset (Fin n) → ℝ,
    IsNormal h ∧ (∀ d ∈ DC, SatisfiesDC h d) ∧ x = ((h Finset.univ : ℝ) : EReal)}

/-- Number of bits of the binary representation of a natural number (at least 1). -/
def bitLength (m : ℕ) : ℕ := max 1 (Nat.log 2 m + 1)

/-- Size of a degree constraint: the number of elements listed in `X` and `Y`, plus the bit
lengths of the numerator and denominator of `c`. -/
def DegreeConstraint.size {n : ℕ} (d : DegreeConstraint n) : ℕ :=
  d.X.card + d.Y.card + bitLength d.cNum + bitLength d.cDen

/-- Size of an instance: `n` (number of variables), plus the sizes of all degree
constraints, plus the bit lengths of the numerator and denominator of the threshold. -/
def size (I : Instance) : ℕ :=
  I.n + (I.DC.map DegreeConstraint.size).sum + bitLength I.bNum + bitLength I.bDen

/-- Yes-instances: all degree constraints are well formed (`X ⊆ Y`, nonzero denominator),
the threshold has nonzero denominator, and the threshold `B` is at most `DC[N_n]`. -/
def IsYes (I : Instance) : Prop :=
  (∀ d ∈ I.DC, d.WellFormed) ∧ I.bDen ≠ 0 ∧
    ((((I.bNum : ℝ) / (I.bDen : ℝ) : ℝ) : EReal) ≤ normalBound I.n I.DC)

end Problem
