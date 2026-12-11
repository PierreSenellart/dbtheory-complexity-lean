import Mathlib

/-!
# The problem `SVC^pdr_{q_{R¬ST}}`

Bienvenu, Figueira, Lafourcade, *Responsibility Measures for Conjunctive Queries
with Negation* (ICDT 2026), Section 4.1 and Proposition 4.15.

The query is fixed: `q_{R¬ST} = ∃x, y. R(x) ∧ ¬S(x, y) ∧ T(y)`, over the schema
`{R, S, T}` with `R`, `T` unary and `S` binary. An instance is a database `D` over
this schema together with a fact `α`; the requested value is the positive-drastic
Shapley value `Sh(D, ξ^pdr_q, α)`, a rational number. `count` returns the natural
number `|D|! · Sh(D, ξ^pdr_q, α)`, i.e. the sum over all linear orderings of `D` of
the marginal contribution `ξ^pdr_q(pred ∪ {α}) - ξ^pdr_q(pred)` of `α`.
-/

namespace Problem

/-- Constants are natural numbers. -/
abbrev Const := ℕ

/-- Facts over the schema `{R, S, T}` of `q_{R¬ST}` (`R`, `T` unary, `S` binary). -/
inductive Fact where
  | R (a : Const)
  | S (a b : Const)
  | T (a : Const)
  deriving DecidableEq, Repr

/-- The constants occurring in a fact. -/
def Fact.consts : Fact → Finset Const
  | .R a => {a}
  | .S a b => {a, b}
  | .T a => {a}

/-- The active domain `const(D)` of a set of facts. -/
def adom (D : Finset Fact) : Finset Const :=
  D.biUnion Fact.consts

/-- All facts over the schema `{R, S, T}` whose constants lie in `C`. -/
def allFacts (C : Finset Const) : Finset Fact :=
  C.image Fact.R ∪ (C ×ˢ C).image (fun p => Fact.S p.1 p.2) ∪ C.image Fact.T

/-- `D⁻`: the facts over the schema, with constants in `const(D)`, that are not in `D`
(closed-world negative part of `D^±`). -/
def negPart (D : Finset Fact) : Finset Fact :=
  allFacts (adom D) \ D

/-- Signed facts over the signed schema `Σ^± = {+R, -R, +S, -S, +T, -T}`. -/
inductive SignedFact where
  | pos (f : Fact)
  | neg (f : Fact)
  deriving DecidableEq, Repr

/-- The constants occurring in a signed fact. -/
def SignedFact.consts : SignedFact → Finset Const
  | .pos f => f.consts
  | .neg f => f.consts

/-- Active domain of a set of signed facts. -/
def signedAdom (E : Finset SignedFact) : Finset Const :=
  E.biUnion SignedFact.consts

/-- `E ⊨ q^±` where `q^± = ∃x, y. +R(x) ∧ -S(x, y) ∧ +T(y)`: there is a valuation of
`x, y` into the constants of `E` sending every atom of `q^±` to a fact of `E`. -/
def satisfiesSignedQuery (E : Finset SignedFact) : Prop :=
  ∃ x ∈ signedAdom E, ∃ y ∈ signedAdom E,
    SignedFact.pos (Fact.R x) ∈ E ∧ SignedFact.neg (Fact.S x y) ∈ E ∧
      SignedFact.pos (Fact.T y) ∈ E

instance (E : Finset SignedFact) : Decidable (satisfiesSignedQuery E) := by
  unfold satisfiesSignedQuery; infer_instance

/-- The signed database `+B ∪ -D⁻`. -/
def posWithContext (D B : Finset Fact) : Finset SignedFact :=
  B.image SignedFact.pos ∪ (negPart D).image SignedFact.neg

/-- `B` is a positive support of `q_{R¬ST}` in `D`: `B ⊆ D` and `+B ∪ -D⁻ ⊨ q^±`. -/
def IsPositiveSupport (D B : Finset Fact) : Prop :=
  B ⊆ D ∧ satisfiesSignedQuery (posWithContext D B)

instance (D B : Finset Fact) : Decidable (IsPositiveSupport D B) := by
  unfold IsPositiveSupport; infer_instance

/-- The wealth function `ξ^pdr_q` on subsets of `D`: `1` if `B` contains a positive
support of `q_{R¬ST}` in `D`, and `0` otherwise. -/
def xiPdr (D B : Finset Fact) : ℤ :=
  if ∃ B' ∈ B.powerset, IsPositiveSupport D B' then 1 else 0

/-- Sum, over all linear orderings of `D` (given as bijections `D ≃ Fin |D|`), of the
marginal contribution `ξ(pred ∪ {α}) - ξ(pred)` of `α`, where `pred` is the set of
facts of `D` preceding `α`. This equals `|D|! · Sh(D, ξ^pdr_q, α)`. Zero if `α ∉ D`. -/
def shapleyNumerator (D : Finset Fact) (α : Fact) : ℤ :=
  if h : α ∈ D then
    ∑ e : (D ≃ Fin D.card),
      let pred : Finset Fact :=
        (D.attach.filter (fun β => e β < e ⟨α, h⟩)).map (Function.Embedding.subtype _)
      xiPdr D (insert α pred) - xiPdr D pred
  else 0

/-- An instance: a database `D` over `{R, S, T}` (a finite set of facts) and a fact `α`. -/
structure Instance where
  db : Finset Fact
  fact : Fact

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def bitLength (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a fact: one unit for the relation symbol plus the binary length of each
constant. -/
def Fact.size : Fact → ℕ
  | .R a => 1 + bitLength a
  | .S a b => 1 + bitLength a + bitLength b
  | .T a => 1 + bitLength a

/-- Size of an instance: total size of the facts of `D` plus the size of `α`. -/
def size (I : Instance) : ℕ :=
  (∑ f ∈ I.db, f.size) + I.fact.size

/-- The natural number `|D|! · Sh(D, ξ^pdr_{q_{R¬ST}}, α)`; `0` when `α ∉ D`. -/
def count (I : Instance) : ℕ :=
  (shapleyNumerator I.db I.fact).toNat

end Problem
