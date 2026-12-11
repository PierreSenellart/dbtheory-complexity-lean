# Notes on `Problem.lean`: the problem RES_set(abcd|be|ef)

The target is Proposition 7.8 of the published paper (Proposition 7.12 in the full
version), first language: "RES_set(abcd|be|ef) … NP-hard". The problem is the one
defined in Section 2 ("Problem statement") of both versions: Res_set(L) takes as
input a database D and k ∈ ℕ, and asks whether RES_set(Q_L, D) ≤ k. Here
L = abcd | be | ef.

## Definitions and their source in the paper

| Lean | Paper |
|------|-------|
| `Letter` | The alphabet Σ. Here Σ = {a, b, c, d, e, f}, the letters of L. |
| `Fact`, `Database` | Section 2, "Databases": a graph database on Σ is a set D ⊆ V × Σ × V of Σ-labeled edges (facts) v –a→ v′. |
| `lang` | The language L = abcd \| be \| ef, given as the list of its three words. |
| `HasWalkFrom` | Section 2, "Regular Path Queries": a walk is a (possibly empty) sequence of consecutive edges v₁ –a₁→ v₂, …, v_k –a_k→ v_{k+1} of D, labeled by a₁⋯a_k. Nodes and edges may repeat (walk semantics). |
| `Satisfies` | The Boolean query Q_L: Q_L(D) = 1 iff D contains an L-walk, i.e. an α-walk for some α ∈ L. |
| `Instance` | The input of Res_set(L): a set database D and a number k ∈ ℕ. |
| `IsYes` | RES_set(Q_L, D) ≤ k (Definition 2.1): the resilience is the minimum of \|D′\| over the contingency sets D′ ⊆ D, meaning those with D \ D′ ⊭ Q_L. So the minimum is ≤ k iff some contingency set has cardinality ≤ k. |
| `size`, `bitLength` | The length of an encoding of the instance (see below). |

## Modeling choices

- **Decision version.** The paper defines the problem as the decision problem
  "RES_set(Q_L, D) ≤ k", and this is the one used here. The paper's convention
  that the minimum over an empty set is +∞ is not needed. ε ∉ L, so D′ = D is
  always a contingency set and the minimum is always finite. The existential
  formulation in `IsYes` is equivalent to "min ≤ k".
- **Alphabet.** The paper does not fix the alphabet of the database beyond "Σ".
  We take Σ to be the six letters of L. A fact whose label is outside L's letters
  could never be part of an L-walk, so it would not change the resilience.
- **Nodes.** The domain V is not specified in the paper. We take nodes to be
  natural numbers, which is enough to give every finite database up to renaming
  of nodes. A walk's intermediate nodes are quantified over ℕ, but any node of a
  walk is incident to a fact of D anyway.
- **Database as `Finset`.** D is a set of facts, so it is a `Finset`: duplicate
  facts cannot occur, which matches set semantics.
- **Language as a list of words.** L is finite, so we give it by its three words.
  `Satisfies` asks for a walk labeled by one of them. This is exactly the
  definition of Q_L for this L.
- **Size.** The paper measures data complexity "as a function of |D|" and gives no
  bit-level encoding. We use the textbook encoding length:
  - for each fact (u, x, v), the binary length of u, plus 1 for the label (the
    alphabet is fixed), plus the binary length of v;
  - plus the binary length of k.

  `bitLength n = max 1 (Nat.size n)`, so 0 takes one bit. This is polynomially
  related to |D| + log k, given that nodes can be numbered 0..2|D|−1.
- **No input restrictions.** The paper places no condition on the input other
  than D being a finite set database and k ∈ ℕ. So `IsYes` contains no extra
  validity condition.
