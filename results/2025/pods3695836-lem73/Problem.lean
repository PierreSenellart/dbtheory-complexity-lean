import Mathlib

/-!
# The decision problem behind Lemma 7.3 (Amezian El Khalfioui & Wijsen)

The numerical query is
`g() := AGG(r) ← S₁(x, c₁), S₂(y, c₂), T(x, y, r)`
with primary keys: the first position of `S₁`, the first position of `S₂`,
and the first two positions of `T`.  The third position of `T` is the only
numerical column.

The fixed part (`Param`) is a positive aggregate operator `F_AGG` having a bounded
descending chain (Definition 7.1), together with the constants `c₁` and `c₂`.
The measured part (`Instance`) is a database instance over `S₁, S₂, T` together
with a finite multiset `X` of non-negative rational numbers.  The question is whether
`⟦GLB-CQA(g())⟧_db` is a number (i.e. not `⊥`) that is `≤ F_AGG(X)`.
-/

namespace Problem

/-! ## Aggregate operators and bounded descending chains -/

/-- `i # t`: the multiset with `i` occurrences of `t` (Definition 7.1). -/
def rep (i : ℕ) (t : ℚ≥0) : Multiset ℚ≥0 := Multiset.replicate i t

/-- A (positive) aggregate operator (Section 5.1): a function on finite multisets of
non-negative rationals whose value on every non-empty multiset is a non-negative
rational.  The value on the empty multiset (the constant `f₀`) is the value of `F` at
`0`; it never influences `GLB-CQA` (see `GlbCqaReturns`). -/
structure AggregateOperator where
  F : Multiset ℚ≥0 → ℚ
  nonneg : ∀ X : Multiset ℚ≥0, X ≠ 0 → 0 ≤ F X

/-- Definition 7.1: `F` has a descending chain witnessed by `s, t ∈ ℚ≥0` if
`F({{s, i#t}}) > F({{s, (i+1)#t}})` for every `i ∈ ℕ`. -/
def IsDescendingChain (F : Multiset ℚ≥0 → ℚ) (s t : ℚ≥0) : Prop :=
  ∀ i : ℕ, F (s ::ₘ rep (i + 1) t) < F (s ::ₘ rep i t)

/-- Definition 7.1: the descending chain given by `s, t` is bounded if for every `i ∈ ℕ`
there is `mᵢ ∈ ℚ≥0` such that for all `j ∈ ℕ_{>0}` and all `k' ≤ k ≤ i`,
`F({{s, k'#t}}) < F({{j#mᵢ, s, k#t}})`. -/
def IsBoundedChain (F : Multiset ℚ≥0 → ℚ) (s t : ℚ≥0) : Prop :=
  ∀ i : ℕ, ∃ m : ℚ≥0, ∀ j : ℕ, 0 < j → ∀ k' k : ℕ, k' ≤ k → k ≤ i →
    F (s ::ₘ rep k' t) < F (rep j m + (s ::ₘ rep k t))

/-- `F` has a bounded descending chain (Definition 7.1). -/
def HasBoundedDescendingChain (F : Multiset ℚ≥0 → ℚ) : Prop :=
  ∃ s t : ℚ≥0, IsDescendingChain F s t ∧ IsBoundedChain F s t

/-- The fixed part of the input: the aggregate operator `F_AGG` (restricted to those with a
bounded descending chain) and the constants `c₁`, `c₂` of the query (not necessarily
distinct).  Non-numerical constants of `dom` are encoded as natural numbers. -/
structure Param where
  agg : AggregateOperator
  bdc : HasBoundedDescendingChain agg.F
  c₁ : ℕ
  c₂ : ℕ

/-! ## Database instances over `S₁, S₂, T` -/

/-- A database instance over the schema of the query: a finite set of `S₁`-facts
`S₁(a, b)`, of `S₂`-facts `S₂(a, b)`, and of `T`-facts `T(a, b, q)` where `q` sits in the
numerical column. -/
structure DB where
  s₁ : Finset (ℕ × ℕ)
  s₂ : Finset (ℕ × ℕ)
  t : Finset (ℕ × ℕ × ℚ)

/-- Inclusion of database instances (as sets of facts). -/
def DB.Sub (r db : DB) : Prop :=
  r.s₁ ⊆ db.s₁ ∧ r.s₂ ⊆ db.s₂ ∧ r.t ⊆ db.t

/-- A database instance is consistent if it contains no two distinct key-equal facts.
Keys: first position of `S₁` and `S₂`, first two positions of `T`. -/
def DB.Consistent (r : DB) : Prop :=
  (∀ f ∈ r.s₁, ∀ g ∈ r.s₁, f.1 = g.1 → f = g) ∧
  (∀ f ∈ r.s₂, ∀ g ∈ r.s₂, f.1 = g.1 → f = g) ∧
  (∀ f ∈ r.t, ∀ g ∈ r.t, f.1 = g.1 → f.2.1 = g.2.1 → f = g)

/-- A repair of `db` is a `⊆`-maximal consistent subset of `db`. -/
def IsRepair (r db : DB) : Prop :=
  r.Sub db ∧ r.Consistent ∧ ∀ r' : DB, r.Sub r' → r'.Sub db → r'.Consistent → r' = r

/-- The embeddings of the body `S₁(x, c₁), S₂(y, c₂), T(x, y, r)` into `r`.  A valuation
`θ` over `{x, y, r}` is represented by the triple `(θ x, θ y, θ r)`; it is an embedding iff
`S₁(θ x, c₁)`, `S₂(θ y, c₂)` and `T(θ x, θ y, θ r)` are facts of `r`. -/
def embeddings (P : Param) (r : DB) : Finset (ℕ × ℕ × ℚ) :=
  r.t.filter (fun e => (e.1, P.c₁) ∈ r.s₁ ∧ (e.2.1, P.c₂) ∈ r.s₂)

/-- `⟦g()⟧_r = F_AGG({{θ₁(r), …, θₙ(r)}})` where `θ₁, …, θₙ` enumerate the embeddings of the
body into `r` (as a multiset).  Numerical values are non-negative in yes-instances, so
`Rat.toNNRat` is the identity on them. -/
def queryValue (P : Param) (r : DB) : ℚ :=
  P.agg.F ((embeddings P r).val.map (fun e => e.2.2.toNNRat))

/-- `GLB-CQA(g())` on `db` returns `o` (`none` standing for `⊥`):
it returns `⊥` iff some repair of `db` falsifies `∃x∃y∃r (S₁(x,c₁) ∧ S₂(y,c₂) ∧ T(x,y,r))`;
otherwise it returns `min {⟦g()⟧_r | r is a repair of db}`. -/
def GlbCqaReturns (P : Param) (db : DB) : Option ℚ → Prop
  | none => ∃ r : DB, IsRepair r db ∧ embeddings P r = ∅
  | some v =>
      (∀ r : DB, IsRepair r db → (embeddings P r).Nonempty) ∧
      IsLeast {w : ℚ | ∃ r : DB, IsRepair r db ∧ w = queryValue P r} v

/-! ## The decision problem -/

/-- The measured input: a database instance (its `S₁`-, `S₂`-, `T`-relations) and a
multiset `X` of numbers, listed with their multiplicities: the bound is `F_AGG(X)`. -/
structure Instance where
  s₁ : Finset (ℕ × ℕ)
  s₂ : Finset (ℕ × ℕ)
  t : Finset (ℕ × ℕ × ℚ)
  bound : List ℚ

/-- The database instance of an input. -/
def Instance.db (I : Instance) : DB := ⟨I.s₁, I.s₂, I.t⟩

/-- Length of the binary representation of a natural number (at least one bit). -/
def natBits (n : ℕ) : ℕ := Nat.log2 n + 1

/-- Size of a rational number: a sign bit plus the binary lengths of the absolute value
of its numerator and of its denominator. -/
def ratBits (q : ℚ) : ℕ := 1 + natBits q.num.natAbs + natBits q.den

/-- Size of an input: the total binary length of all constants of all facts, plus the
binary lengths of the elements of the multiset of the bound. -/
def size (I : Instance) : ℕ :=
  (∑ f ∈ I.s₁, (natBits f.1 + natBits f.2)) +
  (∑ f ∈ I.s₂, (natBits f.1 + natBits f.2)) +
  (∑ f ∈ I.t, (natBits f.1 + natBits f.2.1 + ratBits f.2.2)) +
  (I.bound.map ratBits).sum

/-- The multiset `X` of an input.  Its elements are non-negative in yes-instances, so
`Rat.toNNRat` is the identity on them. -/
def Instance.boundMultiset (I : Instance) : Multiset ℚ≥0 :=
  (I.bound.map Rat.toNNRat : List ℚ≥0)

/-- Yes-instances: every number in the numerical column of `T` and in the multiset `X`
is non-negative (numerical values range over `ℚ≥0`), and `⟦GLB-CQA(g())⟧_db` is a number
(not `⊥`) that is at most `F_AGG(X)`. -/
def IsYes (P : Param) (I : Instance) : Prop :=
  (∀ f ∈ I.t, 0 ≤ f.2.2) ∧ (∀ q ∈ I.bound, 0 ≤ q) ∧
  ∃ v : ℚ, GlbCqaReturns P I.db (some v) ∧ v ≤ P.agg.F I.boundMultiset

end Problem
