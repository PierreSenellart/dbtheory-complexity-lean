# Notes on `Problem.lean`

Problem formalized: `RES_set(aa)`, the problem of Proposition 4.1 of
"Resilience for Regular Path Queries: Towards a Complexity Classification"
(PODS 2025). Following the "Problem statement" paragraph of Section 2, an input
is a database `D` and `k ∈ ℕ`, and the question is whether
`RES_set(Q_L, D) ≤ k`, for the fixed language `L = aa`.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Letter` (single constructor `a`) | the alphabet `Σ` (Section 2, "Formal languages"), here taken to be `{a}` |
| `Fact`, `Database` | graph database `D ⊆ V × Σ × V`, facts `v -a-> v'` (Section 2, "Databases, queries, resilience") |
| `WalkFrom`, `HasWalk` | walks: possibly empty sequences of consecutive edges `v₁ -a₁-> v₂, …, v_k -a_k-> v_{k+1}`, labelled by `a₁⋯a_k`; the `a_i`, `v_i` need not be distinct (Section 2, "Regular Path Queries") |
| `Satisfies L D` | `D ⊨ Q_L`, i.e. `Q_L(D) = 1` iff there is an `L`-walk in `D` |
| `langAA` | the language `aa = {aa}` |
| `ResAtMost L D k` | `RES_set(Q_L, D) ≤ k`, with `RES_set` from Definition 2.1 (minimum `|D'|` over cuts `D' ⊆ D` with `D \ D' ⊭ Q`), including footnote 1 (`+∞` if no cut exists) |
| `Instance` | the input of `RES_set(L)`: a database `D` and `k ∈ ℕ` |
| `IsYes` | `RES_set(Q_{aa}, D) ≤ k` |
| `size` | standard encoding size of `(D, k)` |

## Modeling choices

- **Decision version.** The paper itself defines `RES_set(L)` as the decision
  problem "is `RES_set(Q_L, D) ≤ k`?", and this is what is formalized; the
  minimum of Definition 2.1 is expressed as "there exists a cut of size `≤ k`",
  which is equivalent (and also gives the correct "no" when the resilience is
  `+∞`).
- **Alphabet.** The paper does not fix the alphabet `Σ` for the language `aa`;
  the informal restatement after Proposition 4.1 ("given a directed graph `G`
  … no longer contains any path of length 2") treats the database as a plain
  directed graph. We take `Σ = {a}`, so every fact is labelled `a`. The label
  is kept explicit in the facts so that the definitions follow the paper's
  `V × Σ × V` form.
- **Domain.** Nodes (domain elements) are represented by natural numbers; the
  domain `Adom(D)` is implicit (the nodes occurring in facts).
- **Walks.** A walk may reuse nodes and edges, as in the paper; in particular
  a single self-loop `v -a-> v` is an `aa`-walk. Walks are defined for an
  arbitrary word (the empty word always has the empty walk), and `Q_L` for an
  arbitrary set of words `L`, then specialised to `L = {aa}`.
- **Size.** Each fact counts `1` plus the binary lengths (`Nat.size`) of its
  two node identifiers; `k` counts its binary length; plus a constant `1`.
  The paper measures data complexity in `|D|`; this encoding is polynomially
  related to the number of facts for any reasonable node naming. `k` is taken
  in binary since the paper just says `k ∈ ℕ`.
- **No input restrictions.** The paper places no restriction on the inputs of
  `RES_set(L)`, so `Instance` is plain data (a finite set of facts and a
  number) and no condition is moved into `IsYes`.
