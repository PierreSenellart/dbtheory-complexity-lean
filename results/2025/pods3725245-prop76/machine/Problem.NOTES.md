# Notes on `Problem.lean`

The formalized result is Proposition 7.6 of the published paper ("The resilience problem for the
language ab|bc|ca is NP-hard"), which is Proposition 7.5 in the full version. The problem is
RES_set(L) for L = ab|bc|ca, as defined in Section 2, paragraph "Problem statement": given a
database D and k ∈ ℕ, decide whether RES_set(Q_L, D) ≤ k.

## Correspondence with the paper

| Lean | Paper (Section 2) |
|---|---|
| `Letter` | The alphabet Σ (taken to be {a, b, c}; see choices below). |
| `Node`, `Fact`, `Fact.tail/label/head` | Facts `v →ᵃ v'` of a graph database, with tail `v` and head `v'`. |
| `Database` | "A graph database on the alphabet Σ … is a set of Σ-labeled edges D ⊆ V × Σ × V". |
| `IsWalk` | A walk in D: a possibly empty sequence of consecutive edges `v₁ →^{a₁} v₂, v₂ →^{a₂} v₃, …` of D (repetitions allowed: walk semantics). |
| `walkLabel` | The word `a₁⋯a_k` labeling a walk (an α-walk). |
| `Satisfies L D` | `D ⊨ Q_L`: there is an L-walk in D. |
| `IsContingencySet` | Contingency set: `D' ⊆ D` with `D \ D' ⊭ Q`. |
| `resSet` | Definition 2.1, `RES_set(Q, D) = min_{D' ⊆ D, D \ D' ⊭ Q} |D'|`, with the convention of footnote 3 that the minimum is +∞ when no contingency set exists (an infimum in `ℕ∞` over an empty family is `⊤`). |
| `L` | The language ab|bc|ca = {ab, bc, ca}. |
| `Instance` | The input of RES_set(L): a database D (`db`) and k ∈ ℕ (`k`). |
| `IsYes` | `RES_set(Q_L, D) ≤ k`. |
| `size` | Size of the input encoding (see below). |

## Modeling choices

- **Alphabet.** The paper fixes an alphabet Σ but does not specify it for this proposition; we take
  Σ = {a, b, c}, the set of letters occurring in L. (With a larger alphabet, facts with other labels
  can never be part of an L-walk.)
- **Nodes.** The domain V is not specified in the paper; nodes are natural numbers. The domain of a
  database is implicitly the set of nodes occurring in its facts, which is all that matters for the
  query and for resilience.
- **Database as a set.** Following the set semantics, the database is a `Finset` of facts (no
  multiplicities, no duplicates).
- **Decision version.** The paper itself defines RES_set(L) as the decision problem
  "RES_set(Q_L, D) ≤ k"; this is what `IsYes` states. When no contingency set exists, resilience is
  +∞ and the instance is a no-instance for every k (this cannot actually occur for L = ab|bc|ca,
  since ε ∉ L and removing all facts is a contingency set, but the general definition is kept).
- **No input restrictions.** The problem places no restriction on its inputs, so `Instance` is pure
  data and `IsYes` contains no extra side condition.
- **Size.** The paper measures data complexity in |D|; we use a standard textbook encoding length:
  `k` contributes the length of its binary representation, each fact `(v, x, v')` contributes the
  binary lengths of `v` and `v'` plus 1 for the label (the alphabet is fixed and constant-size).
  `bitLength n = ⌊log₂ n⌋ + 1` (with `bitLength 0 = 1`). This is polynomially related to |D| plus
  the bit-length of node names and k.
