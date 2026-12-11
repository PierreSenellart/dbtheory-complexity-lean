# Notes on `Problem.lean`

The formalized problem is `Res_set(axb|cxd)`, the subject of Proposition 4.12 of
the published paper (numbered Proposition 4.13 in the full version):
"Res_set(axb|cxd) is NP-hard". The problem is defined in Section 2, paragraph
"Problem statement": *given as input a database `D` and `k ∈ ℕ`, decide if
`RES_set(Q_L, D) ≤ k`*, here with `L = axb | cxd`. Footnote 2 confirms that
hardness statements refer to this threshold decision problem.

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `Letter` | The alphabet `Σ` (Section 2, "Formal languages"), fixed to the letters `{a, x, b, c, d}` of `axb|cxd`. |
| `Fact`, `Fact.tail`, `Fact.label`, `Fact.head` | A fact/edge `v --a--> v'` of a graph database, with tail `v` and head `v'` (Section 2, "Databases, queries, resilience"). |
| `Database` | A graph database `D ⊆ V × Σ × V` (set semantics), as a finite set of facts. |
| `L` | The language `axb | cxd` = `{axb, cxd}`. |
| `IsWalk` | A walk in `D`: a (possibly empty) sequence of consecutive edges `v₁ → v₂, v₂ → v₃, …` of `D` (Section 2, "Regular Path Queries"). Nodes and labels may repeat. |
| `walkLabel` | The word `a₁⋯a_k` labeling a walk (an `α`-walk). |
| `Satisfies Lang D` | `D ⊨ Q_L`: `D` contains an `L`-walk (walk semantics). |
| `IsContingencySet` | A contingency set `D' ⊆ D` with `D \ D' ⊭ Q` (after Definition 2.1). |
| `Instance` | Input of `Res_set(L)`: a database `D` and a threshold `k ∈ ℕ`. |
| `size` | Encoding size of an instance (see below). |
| `IsYes` | `RES_set(Q_L, D) ≤ k` (Definition 2.1 + "Problem statement"), expressed as the existence of a contingency set of cardinality `≤ k`. |

## Modeling choices

- **Decision version.** The paper itself defines `Res_set(L)` as the threshold
  problem "`RES_set(Q_L, D) ≤ k`?", so no choice was required beyond following it.
  The minimum in Definition 2.1 is `≤ k` exactly when some contingency set has
  at most `k` facts; this is how `IsYes` is stated, which also handles the
  `+∞` convention (footnote 3) without needing extended naturals: if no
  contingency set exists the instance is a no-instance. (For `axb|cxd`, which
  does not contain the empty word, `D' = D` is always a contingency set.)
- **Alphabet.** The paper does not fix `Σ` for this result; we take
  `Σ = {a, x, b, c, d}`, the letters occurring in the language. Facts with other
  labels could never belong to an `L`-walk.
- **Domain.** The paper's domain `V` is an arbitrary set; we use natural numbers
  as node identifiers (any finite database is isomorphic to one of this form).
  The domain is implicitly the set of nodes occurring in facts.
- **Set semantics.** The database is a `Finset`, so duplicate facts are
  impossible, matching set semantics (`D` is a set of facts).
- **Walks.** The general definition of `L`-walks is kept (arbitrary lists of
  facts satisfying the chaining condition, labeled by a word in `L`), rather than
  a hand-specialized pattern for 3-letter words.
- **Size.** The paper measures data complexity "as a function of `|D|`" without
  fixing an encoding. We use a standard textbook encoding: each fact
  `v --ℓ--> v'` contributes the binary lengths of `v` and `v'` plus one unit for
  the label (from the fixed 5-letter alphabet), and the threshold `k` contributes
  its binary length. `bitLength n = max 1 (Nat.size n)`, so `0` counts as one bit.
- **No input restrictions.** The paper places no condition on the inputs of
  `Res_set(L)`, so `Instance` is pure data and `IsYes` contains no
  well-formedness condition.
