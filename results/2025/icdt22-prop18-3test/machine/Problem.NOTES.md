# Notes on `Problem.lean`

The problem is from Proposition 18, item 3 (testability part): given an RA expression, that is,
an `E`-expression of relational algebra over a database schema `S` for some access schema `E`
(Section 3), decide whether it is **testable** (Definition 14).

## Correspondence with the paper

| Lean | Paper |
|---|---|
| values `ℕ` | the countably infinite set of values `V` (Section 2) |
| `List ℕ` of length `k` | `k`-ary tuple, `V^[k]` identified with `V^k` (Section 2) |
| `Expr` | grammar of `E`-expressions `E ::= R \| L \| α \| E∪E \| E−E \| E×E \| σ_{i=j}(E) \| π_s(E)` (Section 3) |
| `AccessPattern` | access pattern `I ⇝ O` (Definition 1) |
| `Instance` | database schema `S` with the arities `ar(R)`, access schema `E` with the arities `ar(L)` and the sets `E(L)` (Definition 2), and the expression |
| `Expr.arity` | `ar(E)` "defined as usual", together with the well-formedness conditions (`∪`, `−` only between expressions of equal arity; predicates belong to `S`/`E`) |
| `positions k` | `[k] = {1,…,k}` |
| `AccessSchemaWF` | `E(L)` is a set of `ar(L)`-ary access patterns (Definitions 1, 2) |
| `availablePatterns` | `E(L)` plus the trivial pattern `[ar(L)] ⇝ ∅` (Remark 3) |
| `restrict`, `access` | `Access^{I⇝O}_R` (Definition 1) |
| `accessOracle` | the oracle function interpreting the oracle name `L^{I⇝O}` as `Access^{I⇝O}_{λ(L)}`, on encodings (Definitions 8, 9) |
| `Supports` | "relation `R` supports `I ⇝ O`" (Definition 1) |
| `IsInterp` | `E`-interpretation (Definition 5) |
| `IsDatabase` | database over `S` (Section 2.1) |
| `Expr.sem` | semantics `⟦E⟧(λ, D)` (Section 3, "as usual") |
| `OCode`, `OCode.eval` | deterministic machine with oracles (Definition 8) and its output `M^{Ω₁,…,Ω_k}(w)` |
| `oracles` | the oracle family `Ω̄` of an `E`-algorithm under `λ` (Definition 9) |
| `Testable` | `⟦E⟧^{F⇝∅}` uniformly computable (Definitions 9, 14), with `F = pos(E)` |
| `IsYes` | well-formed instance whose expression is testable |
| `size` | number of symbols of the instance, numbers in binary |

## Modeling choices

1. **Values.** `V = ℕ`. The paper only requires a countably infinite set; constants `α ∈ V*`
   in expressions are then lists of natural numbers.
2. **Predicate names.** The paper uses infinite sets `D`, `E` of names with a fixed arity
   function `ar`. An instance lists the database predicates `R₀, R₁, …` with their arities
   (`dbSchema`) and the external predicates `L₀, L₁, …` with their arities and access patterns
   (`accessSchema`); `Expr.db r` / `Expr.ext l` refer to them by index. Names are thus
   the indices; the arities that matter are part of the input.
3. **Positions.** Positions are `1`-based as in the paper (`pos(E) = {1,…,ar(E)}`, `[k]`).
   The paper leaves the well-formedness of `σ_{i=j}` and `π_s` implicit; we require
   `i, j ∈ pos(E)` and every entry of `s` to be in `pos(E)` (`s` may be empty or have repetitions,
   since `s ∈ ℕ*`). Access patterns must satisfy `I, O ⊆ [ar(L)]`.
4. **Ill-formed inputs.** An instance whose expression is not well formed (`Expr.arity = none`)
   or whose access schema has a pattern outside `[ar(L)]` is a no-instance (condition in
   `IsYes`, not in the type).
5. **Trivial access pattern (Remark 3).** The paper "implicitly assume[s] that access schemas
   always contain the access pattern `[ar(L)] ⇝ ∅`". We model this by always adding this pattern
   to `E(L)` (`availablePatterns`), whether or not it is listed in the input: interpretations
   must support it, and algorithms have the corresponding oracle.
6. **Partial tuples.** An `I`-tuple (`I` a finite set of positions) is represented by the list
   of its values at the positions of `I` in increasing order (`restrict`).
7. **Computational model.** Definition 8 uses 3-tape Turing machines with oracles. We use the
   equivalent model of partial recursive functions relative to oracles (Kleene): codes `OCode`
   are those of Mathlib's `Nat.Partrec.Code` with one extra constructor `oracle l I O`, calling the
   oracle named `L_l^{I⇝O}`; `OCode.eval` mirrors `Nat.Partrec.Code.eval`. As in Definition 9 a
   single code must work for all interpretations (uniformity). Oracle names that do not
   correspond to an available pattern of an external predicate of `E` are evaluated as
   everywhere-undefined (the machine has no such oracle).
8. **Encodings** (the paper fixes "some encoding of tuples and relations as words"). Words are
   natural numbers via Mathlib's `Encodable`:
   * the input `(D, α)` is `encode (D, α)` where `D : List (List (List ℕ))` gives, for each
     database predicate, a list of its tuples. Any list (any order, repetitions allowed) whose
     elements form the relation is a valid representation, and the algorithm must be correct for
     all of them;
   * an oracle query is `encode α` for an `I`-tuple `α : List ℕ`; the answer is
     `encode` of the finite set `Access^{I⇝O}_{λ(L)}(α)` as a `Finset (List ℕ)` (Mathlib's
     canonical encoding of finite sets). On numbers that do not decode to a list, the oracle
     answers `0`;
   * the output of `⟦E⟧^{pos(E)⇝∅}(λ, D, α)`, which is either `{()}` (the set containing the
     `∅`-tuple) or `∅`, is encoded as `1` or `0` respectively.
9. **Supported patterns.** "`Access^{I⇝O}_R` is computable" is `Computable (accessOracle R I O)`
   (Mathlib's notion, on encodings); finiteness is required for every `I`-tuple, i.e. for every
   list of length `|I|`.
10. **Quantification in `Testable`.** Correctness is required for every `E`-interpretation `λ`
    (a function from indices to sets of lists; only the values at external predicates of `E`
    are constrained or used), every database over `S`, and every tuple `α` of arity `ar(E)`, as
    in Definitions 9 and 14 (`X = DB(S) × V^{pos(E)}`).
11. **Size.** `size` counts one symbol per schema entry, per access pattern, and per expression
    node, plus the binary length (`bits n = max 1 (Nat.size n)`) of every number occurring in the
    instance: arities, predicate indices, positions in access patterns, selection indices,
    projection lists, and the values of constant tuples.
12. **Intersection** is mentioned in passing in Section 3 (`θ ∈ {∪, ∩, −}`) but is not part of
    the grammar of RA expressions; it is not included.
