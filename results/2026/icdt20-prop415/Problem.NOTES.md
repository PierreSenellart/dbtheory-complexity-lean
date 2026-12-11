# Notes on `Problem.lean`

Paper: Bienvenu, Figueira, Lafourcade, *Responsibility Measures for Conjunctive
Queries with Negation* (ICDT 2026; full version in `paper/full-version.txt`).
Result: Proposition 4.15, about `SVC^pdr_{q_{R¬ST}}` with the fixed query
`q_{R¬ST} = ∃x, y. R(x) ∧ ¬S(x, y) ∧ T(y)`.

## The problem

`SVC^pdr_q` (Section 4.1): given a database `D` and a fact `α ∈ D`, compute
`Sh(D, ξ^pdr_q, α)`. Here the query is fixed, so it is not part of the input.

## Natural number vs. rational value

The Shapley value (Section 2) is
`Sh(D, ξ, α) = (Σ_{(D,<) ∈ O} ξ({β < α} ∪ {α}) − ξ({β < α})) / |O|`, where `O` is the
set of linear orderings of `D`, so `|O| = |D|!`.

`count I` is the numerator `N = Σ_{(D,<) ∈ O} (ξ^pdr(pred ∪ {α}) − ξ^pdr(pred))`,
i.e. `N = |D|! · Sh(D, ξ^pdr_q, α)`. The transformation is:

* from the number to the value: `Sh = N / |D|!`, where `|D|` is the number of facts in
  the instance's database;
* from the value to the number: `N = Sh · |D|!`.

Both directions take polynomial time, because `|D|!` has `O(|D| log |D|)` bits. The
Lean definition computes `N` as an integer and converts it with `Int.toNat`. This
loses no information. `ξ^pdr` is monotone: if `B` contains a positive support, so does
`B ∪ {α}`. So every marginal contribution is `0` or `1`, and `0 ≤ N ≤ |D|!`.

## Definitions and the paper notions they formalize

| Lean | Paper |
|---|---|
| `Const := ℕ` | the infinite set `Const` of constants (Section 2) |
| `Fact` | facts over the schema `{R, S, T}` of `q_{R¬ST}` (`R`, `T` unary, `S` binary) |
| `Fact.consts`, `adom` | `const(D)`, the active domain (Section 2) |
| `allFacts C` | all facts `P(c̄)` over the schema with `const(c̄) ⊆ C` |
| `negPart D` | `D⁻ = (D^±)⁻ = {P(c̄) : const(c̄) ⊆ const(D), P(c̄) ∉ D}` (Section 3.1) |
| `SignedFact` | facts over the signed schema `Σ^±` (`+P(c̄)`, `−P(c̄)`) (Section 3.1) |
| `signedAdom` | constants of a set of signed facts |
| `satisfiesSignedQuery E` | `E ⊨ q^±` with `q^± = ∃x, y. +R(x) ∧ −S(x, y) ∧ +T(y)` (Section 3.1). There is a satisfying assignment (a valuation of the variables into the constants of `E`, Section 2) that maps every atom into `E` |
| `posWithContext D B` | the signed database `+B ∪ −D⁻` |
| `IsPositiveSupport D B` | `B ⊆ D` is a positive support of `q` in `D` iff `+B ∪ −D⁻ ⊨ q^±` (Section 4.1) |
| `xiPdr D B` | `ξ^pdr_q(B) = 1` if `B` contains a positive support of `q` (in `D`), else `0` (Section 4.1) |
| `shapleyNumerator D α` | `|O| · Sh(D, ξ^pdr_q, α)`, the sum over linear orderings in the definition of `Sh` (Section 2) |
| `Instance` | an input `(D, α)` of `SVC^pdr_{q_{R¬ST}}` |
| `size` | encoding size of `(D, α)` |
| `count` | `|D|! · Sh(D, ξ^pdr_{q_{R¬ST}}, α)` |

## Modeling choices

1. **Constants** are natural numbers. The paper only requires an infinite set `Const`.
2. **Schema.** The database is over the query schema `{R, S, T}`, which is what the
   proof of Proposition 4.15 uses ("any database `D` over the query schema
   `{R, S, T}`"). The arities are the ones fixed by the query.
3. **Linear orderings** of `D` are represented as bijections `e : D ≃ Fin |D|`, with
   `β < α` iff `e β < e α`. This is a one-to-one correspondence with the strict linear
   orders on `D`.
4. **Restriction `α ∈ D`.** The paper requires `α ∈ D`. `Instance` carries `α` as plain
   data, and `count` is `0` when `α ∉ D`.
5. **`D⁻` contains negative facts for all relations** (`R`, `S` and `T`), as in the
   paper's definition of `D^±`. Only the `−S` facts can appear in an image of `q^±`.
6. **Satisfying assignments** range over the active domain of the signed database being
   evaluated, which follows the paper's `ν : var(q) → D`. Since `q^±` has only positive
   atoms over `Σ^±` and every variable occurs in an atom, this gives the same result as
   ranging over all constants.
7. **Database representation.** A database is a `Finset Fact`, so it is a set and has no
   duplicates.
8. **Size.** Each fact counts 1 for its relation symbol, plus the binary length of each
   of its constants (`max 1 (Nat.size c)`, so `0` has length 1). The size of an
   instance is the sum of the sizes of the facts of `D`, plus the size of `α`.
