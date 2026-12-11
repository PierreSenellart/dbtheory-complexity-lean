# Notes on Problem.lean

Problem: Theorem 27 of Oriol, "Conjunctive Query Containment with Safe Negation and TGD
One-Boundedness" (ICDT 2026), "Deciding CQ¹¬_HT membership is NP-hard". The input is a boolean
query `q ∈ CQ¹¬`. The question is whether `q ∈ CQ¹¬_HT`, meaning whether `q` satisfies the
Homomorphism Theorem in the sense of Definition 4.

## Definitions and their sources in the paper

| Lean | Paper |
|---|---|
| `QTerm`, `GTerm` | Section 2, "terms": variables, constants, labelled nulls |
| `Atom` | Section 2, "predicate" (name and arity) and "atom" |
| `Query` | Section 2, "boolean CQ"; Section 3, CQ¬ (body with positive atoms and negated atoms), written as in Definition 8 `q() :- p₁ ∧ … ∧ pₘ ∧ ¬n₁ ∧ … ∧ ¬nₖ` |
| `Database` | Section 2, "a database D is a finite set of ground atoms" |
| `QTerm.ground`, `Atom.ground`, `QTerm.subst`, `Atom.subst` | Section 2, substitutions and their application `a[σ]` |
| `Satisfies` | Section 3, `D ⊨ q` for CQ¬ (positive atoms in `D`, negated atoms not in `D` under one ground substitution) |
| `Contained` | Section 2, `q₁ ⊑ q₂` |
| `Hom` | Section 2, homomorphism `q₂ ⇝ q₁`, extended to negation in Section 3 |
| `Safe` | Section 3, safe negation |
| `InCQ1Neg` | Section 3, CQ¹¬: boolean queries with at most one negated atom (safe negation, as everywhere in the paper) |
| `contradictionQuery` | Definition 4, the queries `q_P() :- P(x) ∧ ¬P(x)` |
| `SatisfiesHomTheorem` | Definition 4 |
| `Instance` | the input of the membership problem: a boolean query |
| `size` | standard encoding size of a query (see below) |
| `IsYes` | `q ∈ CQ¹¬` and `q ∈ CQ¹¬_HT` (Definition 4) |

`IsYes` follows the defining condition of CQ¹¬_HT, which is Definition 4. It does not use the
characterisation by uniform one-boundedness of the tgd-version (Theorem 23 / Corollary 24),
because that characterisation is a result of the paper, not a definition.

## Modeling choices

- **Input restriction.** The problem is stated for inputs `q ∈ CQ¹¬`. `Instance` is any query,
  with any number of negated atoms. Two conditions are placed in `IsYes` (through `InCQ1Neg`):
  the query must have safe negation, and it may have at most one negated atom. A query that
  violates either condition is a no-instance. Negated atoms are counted as entries of the list
  `neg`, so a list that repeats the same negated atom counts as two negated atoms.
- **Names.** Predicate names, variables, constants and labelled nulls are all natural numbers.
- **Predicates and arity.** An atom stores a predicate name and a list of arguments, and its
  arity is the length of that list. Following "a predicate is composed of a name and some
  arity", two atoms with the same name but different arities have different predicates.
  Because of this, no per-query arity well-formedness condition is needed.
- **Query terms.** Query terms are variables and constants. Labelled nulls appear only in
  ground atoms, meaning databases. The paper uses variables and constants in its queries, and
  nulls arise from freezing.
- **Bodies as lists.** The body is stored as two lists, positive and negated atoms. Every notion
  (satisfaction, homomorphism, safety) uses only list membership, so order and repetition do
  not matter, except for counting negated atoms as described above. Empty lists are allowed,
  i.e. the paper does not require a body to be nonempty.
- **Ground substitutions.** A ground substitution is a total map from variables to ground terms
  (constants or labelled nulls). Constants are mapped to themselves. Only the values on
  variables that occur in the query matter.
- **Homomorphisms.** A homomorphism between queries is a total map from variables to query
  terms, with constants fixed. It must send each positive (negated) atom of `q₂` to a positive
  (negated) atom of `q₁`.
- **Databases.** Containment quantifies over all finite sets (`Finset`) of ground atoms. A
  ground atom's terms are constants or labelled nulls, and its arity is arbitrary.
- **Contradiction queries `q_P`.** The paper writes `q_P() :- P(x) ∧ ¬P(x)`. Here `x` is taken to
  be a vector of distinct variables (as in Definition 12), and `P` ranges over all predicates,
  i.e. every name and every arity.
- **Range of `q₁`.** Definition 4 quantifies over "any other query `q₁ ∈ CQ¹¬`". Here `q₁` ranges
  over all safe queries with at most one negated atom, and `q₂` itself is included. Including
  it is harmless: `q₂ ⇝ q₂` and `q₂ ⊑ q₂` both always hold.
- **Size.** A term counts as 1 plus the binary length (`Nat.size`) of its name. An atom counts as
  1 plus the binary length of its predicate name plus the sizes of its arguments. A query counts
  as 1 plus the sizes of all its atoms. This is the length of a standard textual encoding, up to
  a constant factor.
