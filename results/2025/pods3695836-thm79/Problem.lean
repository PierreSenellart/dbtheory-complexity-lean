import Mathlib

/-!
# The decision problem behind Theorem 7.9

Numerical query (fixed by the parameter `c₁`, `c₂`):

  `g() := SUM(r) ← S₁(x, c₁), S₂(y, c₂), T(x, y, r)`

with primary keys: first position of `S₁`, first position of `S₂`, first two positions
of `T`. The third attribute of `T` is numeric and holds numbers in `ℕ ∪ {−1}`.

GLB-CQA(g()) maps a database instance `db` to `⊥` if some repair of `db` has no
embedding of the body, and otherwise to `min {⟦g()⟧r | r repair of db}`.
The decision problem asks, given `db` and an integer bound `k`, whether
GLB-CQA(g()) on `db` is a number (not `⊥`) that is at most `k`.

Constants of the (countable) domain `dom` are encoded as natural numbers.
-/

namespace Problem

/-- The fixed part: the two constants `c₁` and `c₂` of the query (not necessarily distinct),
encoded as natural numbers. -/
structure Param : Type where
  c₁ : ℕ
  c₂ : ℕ
  deriving DecidableEq

/-- A database instance over the schema `S₁/2`, `S₂/2`, `T/3`: a finite set of facts for
each relation name. `S₁(a, b)` is stored as `(a, b)`, `S₂(a, b)` as `(a, b)`, and
`T(a, b, v)` as `(a, b, v)`, with `v` the numeric value in the third column. -/
structure DB : Type where
  s₁ : Finset (ℕ × ℕ)
  s₂ : Finset (ℕ × ℕ)
  t : Finset (ℕ × ℕ × ℤ)
  deriving DecidableEq

/-- The measured input: a database instance and an integer bound. -/
structure Instance : Type where
  db : DB
  bound : ℤ
  deriving DecidableEq

/-- Sub-instance relation: every fact of `r` is a fact of `db`. -/
def DB.Sub (r db : DB) : Prop :=
  r.s₁ ⊆ db.s₁ ∧ r.s₂ ⊆ db.s₂ ∧ r.t ⊆ db.t

/-- A database instance is consistent if no two distinct facts are key-equal
(key of `S₁`, `S₂`: first position; key of `T`: first two positions). -/
def DB.Consistent (db : DB) : Prop :=
  (∀ f ∈ db.s₁, ∀ f' ∈ db.s₁, f.1 = f'.1 → f = f') ∧
  (∀ f ∈ db.s₂, ∀ f' ∈ db.s₂, f.1 = f'.1 → f = f') ∧
  (∀ f ∈ db.t, ∀ f' ∈ db.t, f.1 = f'.1 → f.2.1 = f'.2.1 → f = f')

/-- `r` is a repair of `db`: a `⊆`-maximal consistent subset of `db`. -/
def IsRepair (db r : DB) : Prop :=
  r.Sub db ∧ r.Consistent ∧
    ∀ r' : DB, r.Sub r' → r'.Sub db → r'.Consistent → r' = r

/-- The `T`-facts `T(a, b, v)` of `r` that, together with `S₁(a, c₁)` and `S₂(b, c₂)`,
form an embedding of the body `S₁(x, c₁), S₂(y, c₂), T(x, y, r)` into `r`.
Embeddings (valuations of `x, y, r`) are in bijection with these facts. -/
def embeddingFacts (p : Param) (r : DB) : Finset (ℕ × ℕ × ℤ) :=
  r.t.filter (fun f => (f.1, p.c₁) ∈ r.s₁ ∧ (f.2.1, p.c₂) ∈ r.s₂)

/-- The body of `g()` has at least one embedding into `r`. -/
def HasEmbedding (p : Param) (r : DB) : Prop :=
  (embeddingFacts p r).Nonempty

/-- `⟦g()⟧r` when the body has an embedding into `r`: the sum, over the multiset of all
embeddings `θ`, of `θ(r)`. -/
def sumValue (p : Param) (r : DB) : ℤ :=
  ∑ f ∈ embeddingFacts p r, f.2.2

/-- GLB-CQA(g()) on `db`: `none` stands for `⊥` (some repair has no embedding of the
body); otherwise `some` of the minimum of `⟦g()⟧r` over all repairs `r` of `db`. -/
noncomputable def glbCQA (p : Param) (db : DB) : Option ℤ := by
  classical
  exact
    if ∀ r : DB, IsRepair db r → HasEmbedding p r then
      some (sInf {v : ℤ | ∃ r : DB, IsRepair db r ∧ sumValue p r = v})
    else none

/-- The values of the numeric (third) column of `T` lie in `ℕ ∪ {−1}`. -/
def NumericOK (db : DB) : Prop :=
  ∀ f ∈ db.t, -1 ≤ f.2.2

/-- Yes-instances: the numeric column of `T` holds only numbers in `ℕ ∪ {−1}`, and
GLB-CQA(g()) on the database is a number (not `⊥`) that is at most the bound. -/
def IsYes (p : Param) (I : Instance) : Prop :=
  NumericOK I.db ∧ ∃ m : ℤ, glbCQA p I.db = some m ∧ m ≤ I.bound

/-- Length of the binary representation of a natural number (at least one bit). -/
def natBits (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Length of the binary representation of an integer: one sign bit plus the bits of its
absolute value. -/
def intBits (z : ℤ) : ℕ := 1 + natBits z.natAbs

/-- Size of an instance: total binary length of all numbers in all facts, plus that of
the bound. -/
def size (I : Instance) : ℕ :=
  (∑ f ∈ I.db.s₁, (natBits f.1 + natBits f.2)) +
  (∑ f ∈ I.db.s₂, (natBits f.1 + natBits f.2)) +
  (∑ f ∈ I.db.t, (natBits f.1 + natBits f.2.1 + intBits f.2.2)) +
  intBits I.bound

end Problem
