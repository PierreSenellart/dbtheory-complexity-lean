# Notes on `Problem.lean`

The problem is the one of Corollary 26 of Oriol, *Conjunctive Query Containment with Safe
Negation and TGD One-Boundedness* (ICDT 2026). Input: a boolean query `q ∈ CQ¬`. Question:
is `q ∈ CQ¬_HT`? Membership in `CQ¬_HT` is taken from its definition (Definition 3), not
from the one-boundedness characterisation of Theorem 23.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Term` | Section 2, "term". Queries use variables and constants; both are named by natural numbers. |
| `Atom` | Section 2, "atom": an n-ary predicate with n terms. The predicate is the pair (name `pred`, arity `args.length`), following "a predicate is composed of a name and some arity". |
| `Query` | Section 3, boolean CQ with base negated atoms, `q() :- p₁ ∧ … ∧ pₘ ∧ ¬n₁ ∧ … ∧ ¬nₖ` (the form used in Definition 8). `pos` = `[p₁,…,pₘ]`, `neg` = `[n₁,…,nₖ]`. |
| `GroundTerm`, `GroundAtom` | Section 2, ground atom: its terms are constants or labelled nulls. |
| `Database` | Section 2, "a database D is a finite set of ground atoms". |
| `Atom.vars`, `Query.Safe` | Section 3, safe negation: every variable of a negated atom also occurs in at least one positive atom. `CQ¬` = boolean queries satisfying `Safe`. |
| `Term.ground`, `Atom.ground`, `Query.Holds` | Section 3, `D ⊨ q`: there is a ground substitution σ with `a[σ] ∈ D` for each positive atom and `b[σ] ∉ D` for each negated atom. |
| `Contained` | Section 2, `q₁ ⊑ q₂`: for any database D, `D ⊨ q₁` implies `D ⊨ q₂`. |
| `Term.subst`, `Atom.subst`, `Hom` | Sections 2 and 3, homomorphism `q₂ ⇝ q₁` for queries with negation: a substitution sending every positive atom of `q₂` to a positive atom of `q₁` and every negated atom of `q₂` to a negated atom of `q₁`. |
| `contradictionQuery p n` | The queries `q_P() :- P(x) ∧ ¬P(x)` of Definition 3. |
| `InCQHT` | Definition 3 (`CQ¬_HT`), with the requirement that `q₂ ∈ CQ¬`. |
| `Instance` | A query (the input `q ∈ CQ¬` of Corollary 26 / Section 6.1). |
| `size` | Textbook size of the query: summed over all atoms, the predicate name plus every argument. |
| `IsYes` | `q ∈ CQ¬_HT`. |

## Modeling choices

1. **Input restriction placed in `IsYes`.** Corollary 26 considers inputs `q ∈ CQ¬`, i.e.
   with safe negation. `Instance` is any query (data only). Safety is a conjunct of
   `InCQHT`, so an unsafe query is a no-instance.
2. **Quantification over `q₁`.** Definition 3 quantifies over `q₁ ∈ CQ¬`. The
   quantifier therefore ranges over safe queries only (`q₁.Safe →`).
3. **Contradiction queries.** In Definition 3, `x` in `q_P() :- P(x) ∧ ¬P(x)` is taken to be a
   vector of pairwise distinct variables, as in Definition 12 ("a vector of different
   variables"). The arity of `P` is that of the vector. The existential ranges over every
   predicate (name `p`, arity `n`).
4. **Names.** Predicate names, variables, constants and labelled nulls are natural numbers.
   Constants, variables and nulls are separate sorts (constructors), so the same number can
   name a variable and also a constant without being the same term.
5. **No labelled nulls in queries.** Queries contain variables and constants only. (One
   example in Section 2 writes a `#z` inside a query, which looks like a typo.) Databases
   contain constants and labelled nulls. Query evaluation treats both as ordinary domain
   elements.
6. **Substitutions.** A homomorphism is a total function from variable names to query terms
   that fixes constants. Only its values on the variables of `q₂` matter. A ground
   substitution, used to evaluate queries, is a total function from variable names to
   ground terms.
7. **Conjunctions as lists.** The positive and negated parts of a body are lists, read as
   conjunctions: only membership is used, so order and repetitions have no effect. Either
   list may be empty. The paper explicitly allows zero negated atoms (Section 5.1). It does
   not explicitly require at least one positive atom, and no such requirement is imposed.
8. **Size.** Every predicate name, variable and constant counts with the length of its binary
   representation (`max 1 (Nat.size n)`). Each term costs one more unit for its kind
   (variable or constant), each atom one more unit, and the whole query one more unit.
