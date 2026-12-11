# Notes on `Problem.lean`

Target result: Theorem 6.1 (full version: "Let L be an infix-free finite language that
contains a word with a repeated letter. Then Res_set(L) is NP-complete"; the published
version says "reduced" instead of "infix-free", and the two notions are the same).
We get one decision problem `Res_set(L)` for each fixed language `L`.

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `IsStrictInfix β α` | Section 2, "Formal languages": `β` is an infix of `α` if `α = δβγ`. It is a *strict* infix if also `δγ ≠ ε`. |
| `IsReduced L` | Section 2: `IF(L) = reduce(L) = {α ∈ L | no strict infix of α is in L}`. `L` is infix-free (reduced) if `L = IF(L)`. This is the same as saying that no word of `L` has a strict infix in `L`. |
| `HasRepeatedLetter α` | Section 6: `α = β a γ a δ` for some `a ∈ Σ` and `β, γ, δ ∈ Σ*`. |
| `Param` | The fixed part: a finite alphabet `Σ` and a finite language `L ⊆ Σ*` that is reduced and contains a word with a repeated letter. These are the hypotheses of Theorem 6.1. |
| `Fact` | A fact or edge `v -a-> v'` of a graph database, stored as the triple `(v, a, v')` (tail, label, head). |
| `Instance` | The input of `Res_set(L)` (Section 2, "Problem statement"): a database `D` and a number `k ∈ ℕ`. |
| `bits`, `size` | The size of the input (see below). |
| `WalkFrom`, `HasWalk` | Section 2, "Regular Path Queries": a walk is a possibly empty sequence of consecutive edges `v₁ -a₁-> v₂, …, v_m -a_m-> v_{m+1}` in `D`, labeled by `a₁⋯a_m`. Nodes and labels may repeat. |
| `Satisfies D L` | `D ⊨ Q_L`, i.e., `D` contains an `L`-walk. This is the walk semantics the paper uses. |
| `IsContingencySet` | Definition 2.1: `D' ⊆ D` such that `D \ D' ⊭ Q`. |
| `IsYes` | `Res_set(L)`: decide whether `RES_set(Q_L, D) ≤ k`. Here `RES_set(Q_L, D)` is the minimum `|D'|` over the contingency sets `D'` (Definition 2.1), and it is `+∞` when no contingency set exists. So "resilience ≤ k" means exactly "some contingency set has at most `k` facts". If no contingency set exists, the instance is a no-instance, which matches the `+∞` convention. |

## Modeling choices

- **Letters and nodes.** Letters of `Σ` and nodes of the domain `V` are natural numbers.
  The paper leaves the alphabet abstract. Any finite alphabet can be renamed into `ℕ`.
- **Alphabet in the parameter.** A database on `Σ` is a set `D ⊆ V × Σ × V`, and `Σ` is
  fixed along with `L`. So `Param` carries `Σ` as a finite set (`alphabet`) and requires
  `L ⊆ Σ*`.
- **Labels outside `Σ`.** `Instance` itself puts no limit on the fact labels. `IsYes`
  requires every label of `D` to be in `Σ`, so a database that uses a letter outside `Σ`
  is a no-instance.
- **Proof fields in `Param`.** `Param` is a structure whose proof fields are exactly the
  restrictions that Theorem 6.1 places on the fixed part. `Instance` holds data only: a
  `Finset` of facts and a natural number `k`.
- **Database as a finite set.** In set semantics a database is a finite set of facts. The
  domain is implicit: it is the set of nodes that occur in facts.
- **Empty word.** Following the paper, the empty word labels the empty walk, which exists
  in every database (`WalkFrom D v [] = True`, and the node type `ℕ` is nonempty). For the
  languages in `Param` this does not matter: a reduced language that contains a word with
  a repeated letter cannot contain `ε`.
- **Size.** Each number counts for the length of its binary representation, written
  `bits n = Nat.size n + 1` so that `0` takes one bit. The size of an instance is the sum,
  over all facts, of the bit lengths of the tail, label and head, plus the bit length of
  `k`. This is the usual encoding length of a database as a list of facts. It is at least
  the number of facts `|D|`, which is the measure the paper uses for data complexity. The
  paper does not say how `k` is encoded, so it is taken in binary.
