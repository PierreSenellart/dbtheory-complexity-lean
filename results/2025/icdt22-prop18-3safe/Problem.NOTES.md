# Notes on `Problem.lean`

The problem: Proposition 18, item 3, for safety, from "Queries with External Predicates"
(ICDT 2025). **Input:** an access schema `E`, a database schema `S`, and an `E`-expression
of RA over `S`. **Question:** is the expression safe? This means that `⟦E⟧(λ, D)` is
finite for every `E`-interpretation `λ` and every database `D` over `S` (Definition 11,
applied to RA expressions in Section 3).

## How each definition maps to the paper

| Lean | Paper |
|---|---|
| `Value := ℕ` | the countably infinite set of values `V` (Section 2) |
| `Tuple := List ℕ` | `k`-ary tuples, identified with `V^k` (Section 2) |
| `AccessPattern := Finset ℕ × Finset ℕ` | access pattern `I ⇝ O` (Definition 1) |
| `Expr` | grammar of `E`-expressions of RA: `R \| L \| α \| E∪E \| E−E \| E×E \| σ_{i=j}(E) \| π_s(E)` (Section 3) |
| `Instance` | an access schema `E` (Definition 2), a database schema `S` with the arity function `ar` (Section 2.1), and an RA expression |
| `arity`, `WellFormed` | arity `ar(E)` of an expression ("defined as usual"); the requirement that `∪` and `−` take arguments of equal arity; and well-formedness of the access schema (`k`-ary patterns for a `k`-ary predicate, Definitions 1–2) |
| `IsPatternOfArity`, `AccessSchemaWF` | "a `k`-ary access pattern is an access pattern over `[k]`"; `E(L)` is a set of `ar(L)`-ary patterns (Definitions 1, 2) |
| `restrict`, `access` | "`γ` extends `α`" and `Access^{I⇝O}_R` (Section 2, Definition 1) |
| `Supports` | "`R` supports `I ⇝ O`" (Definition 1) |
| `trivialPattern` | `[ar(L)] ⇝ ∅` (Remark 3) |
| `IsInterpretation` | `E`-interpretation (Definition 5), together with Remark 3 |
| `IsDatabase` | database over `S` (Section 2.1) |
| `eval` | semantics `⟦E⟧(λ, D)` ("the rest of the inductive definition is as usual") |
| `IsSafe` | safety (Definition 11) of the query `⟦E⟧` |
| `IsYes` | well-formed and safe |
| `size` | textbook encoding size of the instance |

## Modeling choices

1. **Values.** The paper only says that `V` is a countably infinite set that contains
   integers, floats, etc., and that it is accessed through a fixed encoding. We take `V = ℕ`.
2. **Predicate names and the arity function.** `D` and `E` are disjoint infinite sets of
   names with a fixed arity function `ar`. In the formalization, a database predicate is
   `Expr.db R` and an external predicate is `Expr.ext L`, with `R, L ∈ ℕ`. The database schema
   `S` is `{0, …, n−1}`, where `n = dbSchema.length`, and `ar(R) = dbSchema[R]`. The access
   schema has domain `{0, …, m−1}`, where `m = accessSchema.length`, and
   `accessSchema[L] = (ar(L), E(L))`. This is the same as the paper up to renaming of
   predicates. The instance only needs `ar` on the predicates of `S` and `E`.
3. **Positions are 1-based**, as in the paper: positions of an expression are `1..ar(E)`,
   and `I, O ⊆ [k] = {1, …, k}`.
4. **Ill-formed inputs are no-instances.** The paper only considers well-formed inputs:
   - every `R` used belongs to `S` and every `L` used belongs to `E`;
   - `∪` and `−` take arguments of equal arity;
   - in `σ_{i=j}(E)` and `π_s(E)`, `i`, `j` and the entries of `s` are positions of `E`
     ("defined as usual");
   - the access patterns of a `k`-ary external predicate are `k`-ary.

   These conditions are not enforced in `Instance`. They are part of `IsYes`
   (`WellFormed`), so an input that violates them is a no-instance. On well-formed inputs
   the defaults used in `eval` and `restrict` (`getD … 0`) are never reached.
5. **Intersection.** The paper mentions `θ ∈ {∪, ∩, −}` when it states the equal-arity
   condition, but its grammar has no `∩`. We follow the grammar (`∩` is derivable, e.g.
   `E₁ − (E₁ − E₂)`).
6. **Encoding of partial tuples.** An `I`-tuple, i.e. a function `I → V`, is encoded as
   the list of its values at the positions of `I` in increasing order (`restrict`). An
   `O`-tuple is encoded the same way. `Access^{I⇝O}_R(α)` is the set of such encoded
   `O`-tuples `β` for which some `γ ∈ R` restricts to `α` on `I` and to `β` on `O`.
7. **Computability of `Access`.** "The function `Access^{I⇝O}_R` is computable" is
   formalized with Mathlib's `Computable`: there is a computable `f : List ℕ → List (List ℕ)`
   such that, for every `I`-tuple `α`, the set of entries of `f α` is exactly
   `Access^{I⇝O}_R(α)`. Finiteness of `Access^{I⇝O}_R(α)` is also stated explicitly, as in
   Definition 1.
8. **Remark 3.** The paper implicitly assumes that every access schema contains the
   trivial pattern `[ar(L)] ⇝ ∅`. We follow this: an `E`-interpretation must support every
   pattern in `E(L)` and also `[ar(L)] ⇝ ∅`, i.e. membership in `λ(L)` is decidable. The
   instance does not need to list this pattern.
9. **Interpretations and databases as total functions.** `λ` and `D` are functions
   `ℕ → Set (List ℕ)`. Only their values on names in `E` and `S` are constrained, and only
   those values affect the semantics of a well-formed expression.
10. **Size.** Each number counts as the length of its binary representation (at least 1).
    This applies to predicate names, arities, constant values, positions in selections and
    projections, and positions in access patterns. Each expression node, list entry, schema
    entry and access pattern adds 1. The size of the instance is the sum of the sizes of
    the database schema, the access schema and the expression. The paper does not fix an
    encoding, so this is the standard choice.
