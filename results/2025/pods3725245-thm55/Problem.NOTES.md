# Notes on `Problem.lean`

Paper: Amarilli, Gatterbauer, Makhija, Monet, *Resilience for Regular Path Queries: Towards a
Complexity Classification* (PODS 2025). Formalized result: Theorem 5.5 of the published version
(Theorem 5.3 of the full version), "If L is four-legged then RES_set(L) is NP-hard". There is one
decision problem RES_set(L) per four-legged language L (data complexity).

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Letter n` (= `Fin n`), words as `List (Letter n)` | Alphabet Σ, words Σ* (Section 2, "Formal languages") |
| `IsStrictInfix α β` | strict infix: β = δαγ with δγ ≠ ε (Section 2) |
| `Reduced L` | L = reduce(L), where reduce(L) = {α ∈ L : no strict infix of α is in L} (Section 2, "Regular Path Queries"; called *infix-free* in the full version) |
| `FourLegged L` | Definition 5.3 (Four-legged): L is reduced, and there are a letter x and α, β, γ, δ ∈ Σ⁺ with αxβ ∈ L, γxδ ∈ L, αxδ ∉ L |
| `Param` | the fixed language L over Σ, restricted to four-legged languages (the hypothesis of Theorem 5.5) |
| `Fact`, `Instance.facts` | graph database D ⊆ V × Σ × V, facts `v →a→ v'` (Section 2, "Databases, queries, resilience") |
| `Instance.k` | the threshold k ∈ ℕ of the problem RES_set(L) (Section 2, "Problem statement") |
| `WalkFrom`, `HasWalk` | walks in D (possibly empty sequences of consecutive edges) and α-walks (Section 2, "Regular Path Queries") |
| `SatisfiesRPQ L D` | Q_L(D) = 1 iff D contains an L-walk |
| `ResilienceAtMost L D k` | RES_set(Q_L, D) ≤ k, with RES_set from Definition 2.1 (min of \|D'\| over contingency sets D' ⊆ D with D \ D' ⊭ Q_L; +∞ if there is none) |
| `IsYes P I` | yes-instances of RES_set(L): "given as input a database D and k ∈ ℕ, decide if RES_set(Q_L, D) ≤ k" |
| `size` | textbook encoding size of (D, k) |

## Modeling choices

- **Decision version.** The paper defines RES_set(L) directly as the threshold decision problem
  "RES_set(Q_L, D) ≤ k" (Section 2; footnote 2 of the full version states that all
  NP-hardness statements refer to this threshold problem). This is what `IsYes` encodes.
- **Resilience ≤ k as an existential.** `RES_set(Q_L, D) ≤ k` is expressed as the existence of a
  contingency set D' ⊆ D with |D'| ≤ k. This matches the paper's min-definition, including its
  convention that the resilience is +∞ (hence not ≤ k) when no contingency set exists.
- **Alphabet.** The paper does not fix the alphabet. It is modeled as a finite alphabet
  `Fin alphabetSize` that is part of the fixed parameter (the graph-database signature is Σ, a
  finite relational signature of binary relations). The language L is an arbitrary
  `Set (List (Fin alphabetSize))`, not necessarily regular, since the paper notes that
  Theorem 5.5 applies to arbitrary languages.
- **Parameter restriction.** `Param` carries the proof that L is four-legged, so the parameter
  space is exactly the four-legged languages, as Theorem 5.5 requires.
- **Encoding of databases.** The node domain V is ℕ (node identifiers are natural numbers), and
  the active domain is the set of nodes that occur in facts. Labels are encoded by the index
  (a natural number) of the letter in `Fin alphabetSize`, because `Instance` cannot depend on
  the parameter. A database is a *set* of facts (`Finset`), as in set semantics.
- **Database must be on Σ.** The paper takes databases on the alphabet Σ of L. A fact whose
  label is ≥ `alphabetSize` is not a letter of Σ. Following the instructions, this well-formedness
  condition is part of `IsYes` (`OnAlphabet`), so an instance that uses such a label is a
  no-instance.
- **Walks.** A walk labeled by a = a₁⋯a_m is a sequence of nodes u = v₁, …, v_{m+1} with
  (v_i, a_i, v_{i+1}) ∈ D. Nodes and letters may repeat (walk semantics, as in the paper). The
  empty word is labeled by the empty walk, which always exists (even in the empty database),
  matching the paper's remark that Q_L holds on every database if ε ∈ L.
- **Size.** `size` is the sum over facts of the binary lengths of the tail node, label, and head
  node, plus the binary length of k. `binLength m = max 1 (Nat.size m)`, so each number takes at
  least one bit. The paper does not say k is given in unary, so it is counted in binary.
