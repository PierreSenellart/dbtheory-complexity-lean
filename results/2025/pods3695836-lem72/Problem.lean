import Mathlib

/-!
# The decision problem behind Lemma 7.2

Paper: A. Amezian El Khalfioui and J. Wijsen, *Computing Range Consistent Answers to
Aggregation Queries via Rewriting* (PODS 2024).

The numerical query is
  `g() := AGG(r) ← R(x, y, r), S₁(y, x), S₂(y, x)`
where the primary key of each of `R`, `S₁`, `S₂` is its first position and the third
position of `R` is a numerical column (values in `ℚ≥0`).

For a fixed aggregate operator `F_AGG` with a descending chain, the decision problem asks,
given a database instance `db` over `R, S₁, S₂` and a finite multiset `X` of non-negative
rational numbers, whether `GLB-CQA(g())` returns `F_AGG(X)` on `db`.
-/

namespace Problem

/-! ## The fixed part: an aggregate operator with a descending chain -/

/-- A (positive) aggregate operator (Section 5.1): a function `F` from finite multisets of
non-negative rationals to rationals, with `F X ∈ ℚ≥0` whenever `X ≠ ∅`; the value
`F ∅ = f₀` is an arbitrary rational constant. In addition, `F` has a descending chain
(Definition 7.1): there are `s, t ∈ ℚ≥0` such that for every `i ∈ ℕ`,
`F {{s, i#t}} > F {{s, (i+1)#t}}`. -/
structure Param where
  /-- The aggregate operator `F_AGG`; `F 0` is the value `f₀` on the empty multiset. -/
  F : Multiset ℚ≥0 → ℚ
  /-- On non-empty multisets, `F` returns a non-negative rational number. -/
  nonneg : ∀ X : Multiset ℚ≥0, X ≠ 0 → 0 ≤ F X
  /-- `F` has a descending chain (Definition 7.1). -/
  descendingChain : ∃ s t : ℚ≥0, ∀ i : ℕ,
    F (s ::ₘ Multiset.replicate (i + 1) t) < F (s ::ₘ Multiset.replicate i t)

/-! ## The measured part: an encoded database instance and a target multiset -/

/-- An instance: a database instance over the relation names `R` (arity 3), `S₁`, `S₂`
(arity 2), together with a multiset `X` of numbers: the candidate value of `GLB-CQA(g())` is `F_AGG(X)`.
Constants in non-numerical positions are encoded by natural numbers. A non-negative rational
number is encoded by a pair `(numerator, denominator)` of natural numbers.
* `R` contains a tuple `(a, b, n, d)` for the fact `R(a, b, n/d)`;
* `S1` contains a pair `(b, a)` for the fact `S₁(b, a)`;
* `S2` contains a pair `(b, a)` for the fact `S₂(b, a)`;
* `target` lists the elements of `X`, with their multiplicities: a pair `(n, d)` for the
  number `n/d`. -/
structure Instance where
  R : Finset (ℕ × ℕ × ℕ × ℕ)
  S1 : Finset (ℕ × ℕ)
  S2 : Finset (ℕ × ℕ)
  target : List (ℕ × ℕ)

/-- Length of the binary representation of a natural number (`0` has length `1`). -/
def bits (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of an instance: one unit per fact plus the binary lengths of all numbers in it,
plus one unit per element of the target multiset and the binary lengths of its numerator
and denominator. -/
def size (I : Instance) : ℕ :=
  (I.R.sum fun f => 1 + bits f.1 + bits f.2.1 + bits f.2.2.1 + bits f.2.2.2) +
  (I.S1.sum fun f => 1 + bits f.1 + bits f.2) +
  (I.S2.sum fun f => 1 + bits f.1 + bits f.2) +
  (I.target.map fun f => 1 + bits f.1 + bits f.2).sum

/-! ## Database instances, repairs, and `GLB-CQA(g())` -/

/-- A database instance over the schema `R(x̲, y, r)`, `S₁(y̲, x)`, `S₂(y̲, x)`:
a finite set of `R`-facts `R(a, b, q)` (with `q ∈ ℚ≥0` in the numerical column),
a finite set of `S₁`-facts and a finite set of `S₂`-facts. -/
structure DB where
  R : Finset (ℕ × ℕ × ℚ≥0)
  S1 : Finset (ℕ × ℕ)
  S2 : Finset (ℕ × ℕ)

/-- Inclusion of database instances (as sets of facts). -/
def DB.Sub (d e : DB) : Prop :=
  d.R ⊆ e.R ∧ d.S1 ⊆ e.S1 ∧ d.S2 ⊆ e.S2

/-- A database instance is consistent if it contains no two distinct key-equal facts;
the primary key of every relation name is its first position. -/
def DB.Consistent (d : DB) : Prop :=
  (∀ f ∈ d.R, ∀ f' ∈ d.R, f.1 = f'.1 → f = f') ∧
  (∀ f ∈ d.S1, ∀ f' ∈ d.S1, f.1 = f'.1 → f = f') ∧
  (∀ f ∈ d.S2, ∀ f' ∈ d.S2, f.1 = f'.1 → f = f')

/-- `r` is a repair of `db`: a `⊆`-maximal consistent subset of `db`. -/
def IsRepair (r db : DB) : Prop :=
  r.Sub db ∧ r.Consistent ∧
  ∀ r' : DB, r.Sub r' → r'.Sub db → r'.Consistent → r' = r

/-- The embeddings of the body `R(x, y, r), S₁(y, x), S₂(y, x)` into `d`: each embedding
`θ` is identified with the triple `(θ x, θ y, θ r)`, i.e. with the `R`-fact
`R(θ x, θ y, θ r)` of `d` such that `S₁(θ y, θ x)` and `S₂(θ y, θ x)` are in `d`. -/
def embeddings (d : DB) : Finset (ℕ × ℕ × ℚ≥0) :=
  d.R.filter fun e => (e.2.1, e.1) ∈ d.S1 ∧ (e.2.1, e.1) ∈ d.S2

/-- The value `⟦g()⟧_d = F {{θ₁(r), …, θₙ(r)}}` where `θ₁, …, θₙ` enumerate all
embeddings of the body into `d` (this is `F ∅ = f₀` if there is none). -/
def queryValue (p : Param) (d : DB) : ℚ :=
  p.F ((embeddings d).val.map fun e => e.2.2)

/-- `GLB-CQA(g())` returns the rational number `v` on `db`: no repair of `db` falsifies
`∃x ∃y ∃r (R(x, y, r) ∧ S₁(y, x) ∧ S₂(y, x))` (otherwise the output is `⊥`), and `v` is
the minimum of `⟦g()⟧_r` over all repairs `r` of `db`. -/
def GlbCqaEq (p : Param) (db : DB) (v : ℚ) : Prop :=
  (∀ r : DB, IsRepair r db → (embeddings r).Nonempty) ∧
  IsLeast {w : ℚ | ∃ r : DB, IsRepair r db ∧ queryValue p r = w} v

/-- The database instance encoded by an instance. -/
def Instance.db (I : Instance) : DB where
  R := I.R.image fun f => (f.1, f.2.1, (f.2.2.1 : ℚ≥0) / (f.2.2.2 : ℚ≥0))
  S1 := I.S1
  S2 := I.S2

/-- The target multiset `X` encoded by an instance. -/
def Instance.targetMultiset (I : Instance) : Multiset ℚ≥0 :=
  (I.target.map fun f => (f.1 : ℚ≥0) / (f.2 : ℚ≥0) : List ℚ≥0)

/-- An instance is well formed if every encoded rational number has a non-zero
denominator. -/
def Instance.WellFormed (I : Instance) : Prop :=
  (∀ f ∈ I.R, f.2.2.2 ≠ 0) ∧ ∀ f ∈ I.target, f.2 ≠ 0

/-- Yes-instances: well-formed instances whose database instance `db` and multiset `X` satisfy
`⟦GLB-CQA(g())⟧_db = F_AGG(X)`, for `g() := AGG(r) ← R(x̲, y, r), S₁(y̲, x), S₂(y̲, x)` with
`AGG` interpreted by the aggregate operator `p.F`. -/
def IsYes (p : Param) (I : Instance) : Prop :=
  I.WellFormed ∧ GlbCqaEq p I.db (p.F I.targetMultiset)

end Problem
