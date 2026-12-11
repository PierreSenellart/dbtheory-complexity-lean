# Notes on `Problem.lean`: the problem `RES_set(abcd|bef)`

Source: Proposition 7.8 of the conference paper (`paper.txt`), the same as
Proposition 7.12 of the full version: "RES_set(abcd|be|ef) and RES_set(abcd|bef)
are NP-hard". This file formalizes the second problem, `RES_set(abcd|bef)`.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Letter` | The alphabet Σ (Sec. 2, "Formal languages"). Here Σ = {a, b, c, d, e, f}. |
| `L` | The language `abcd \| bef` (a regular expression with union `\|`), i.e. the finite set {abcd, bef}. Words are `List Letter`. |
| `Fact`, `Database` | Graph database (Sec. 2, "Databases, queries, resilience"): a set `D ⊆ V × Σ × V` of facts `v -a-> v'`. |
| `WalkFrom`, `HasWalk` | Walk, α-walk (Sec. 2, "Regular Path Queries"): a possibly empty sequence of consecutive edges `v₁ -a₁-> v₂, …, v_k -a_k-> v_{k+1}` labeled `a₁⋯a_k`; nodes and letters need not be distinct (walk semantics). |
| `Satisfies` | The Boolean RPQ `Q_L`: `Q_L(D) = 1` iff `D` contains an `L`-walk. |
| `Instance` | Input of `RES_set(L)` (Sec. 2, "Problem statement"): a database `D` and `k ∈ ℕ`. |
| `IsYes` | `RES_set(Q_L, D) ≤ k`, where `RES_set(Q, D) = min { |D'| : D' ⊆ D, D \ D' ⊭ Q }` (Definition 2.1). |
| `size` | Encoding length of `(D, k)` (see below). |

## Modeling choices

- **Decision version.** The paper defines `RES_set(L)` itself as a decision
  problem: given `D` and `k`, decide whether `RES_set(Q_L, D) ≤ k` (footnote 2
  and "Problem statement" of the full version). `IsYes` states this as the
  existence of a contingency set `D' ⊆ D` with `|D'| ≤ k`. This is equivalent to
  "minimum ≤ k" (the minimum is over a finite non-empty family, since `ε ∉ L` and
  so `D' = D` is always a contingency set). The convention resilience = +∞ never
  applies here.
- **Alphabet.** The paper does not fix Σ explicitly for this language. We take Σ
  to be exactly the six letters occurring in `abcd|bef`. Facts with other labels
  could never belong to an `L`-walk, so adding letters would not change the
  problem in any essential way.
- **Nodes.** The domain `V` is left abstract in the paper; we use natural numbers
  as node identifiers. The domain is implicitly the set of nodes occurring in
  facts; isolated nodes play no role.
- **Database representation.** `D` is a `Finset` of triples, which matches the
  set semantics (no duplicate facts). Instances carry data only; no conditions
  are imposed on the inputs.
- **Size.** The paper measures complexity in `|D|` (data complexity, the
  language being fixed). We use a standard bit-encoding length: for each fact,
  the binary lengths of its two node identifiers, plus 1 for the label (fixed
  alphabet), plus 1 as a separator; plus the binary length of `k`. `binLen n`
  is `max 1 (Nat.size n)`, so `0` takes one bit. This is polynomially related
  to the number of facts `|D|` for any reasonable naming of the nodes.
