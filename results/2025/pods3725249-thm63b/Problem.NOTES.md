# Notes on `Problem.lean`

The problem is `eval-#^fms_ACQ` from Theorem 6.3 (second sentence) of the paper. The paper
defines it in Section 5 (Section 6 of the full version): given a query `q ∈ ACQ`, a number
`k` and a database `D`, compute `#^fms_q(k, D)`, which is the number of minimal supports of
`q` in `D` with exactly `k` facts. The query is part of the input.

## Definitions and the paper's notions they formalize

| Lean | Paper |
|---|---|
| `Term` (`var x` / `const c`) | terms over the disjoint infinite sets `Var`, `Const` (Sec. 2) |
| `Atom` | relational atom `R(t̄)` with `t̄ ∈ (Const ∪ Var)^k` (Sec. 2) |
| `Fact` | fact: an atom containing only constants (Sec. 2) |
| `CQ` (list of atoms) | CQ `q = ∃x̄ φ` with `φ` a conjunction of atoms and `x̄ = vars(φ)` (Sec. 2) |
| `Database` (`Finset Fact`) | database: a finite set of facts (Sec. 2) |
| `Term.vars`, `Atom.vars`, `CQ.vars`, `CQ.atoms`, `Database.consts` | `vars(·)`, `atoms(q)`, `const(D)` (Sec. 2) |
| `usedSignatures`, `OverCommonSchema` | schema: a finite set of relation symbols, each with a positive arity. `q` and `D` are over the same schema `Σ` (Sec. 2) |
| `Term.image`, `Atom.image`, `Satisfies` | CQ semantics: `D ⊨ q` iff there is a homomorphism `h : term(q) → term(D)` with `R(h(t̄)) ∈ D` for every atom `R(t̄)` of `q`, and `h(c) = c` for every `c ∈ const(q)` (Sec. 2) |
| `IsMinimalSupport` | support / minimal support: `S ⊨ q`, and `S` properly contains no other support (Sec. 2) |
| `minimalSupports q D` | `MS_q(D)`, the minimal supports for `q` that are subsets of `D` (Sec. 2) |
| `countFixedSizeMS q k D` | `#^fms_q(k, D)`, the number of minimal supports of `q` in `D` with exactly `k` facts (Sec. 5) |
| `AtomVertex`, `IsJoinTree`, `IsAcyclic` | ACQ: there is a tree whose vertices are `atoms(q)` such that `vars(α) ∩ vars(α') ⊆ vars(β)` whenever `β` lies on the unique simple path between `α` and `α'` (Sec. 2) |
| `Instance` | an input `(q, k, D)` of `eval-#^fms_ACQ` |
| `count` | the value `#^fms_q(k, D)` |
| `size` | the size of the encoding of `(q, k, D)` |

## Modeling choices

1. **Constants, variables, relation names.** All three are natural numbers. Variables and
   constants are kept apart by the two constructors of `Term`, which gives the paper's
   disjoint sets `Var` and `Const`. Queries may contain constants: the class ACQ of the
   second sentence of Theorem 6.3 allows them. Only the first sentence of the theorem is
   restricted to constant-free queries.
2. **Schema.** No explicit schema is stored in an instance. The schema is taken to be the
   set of (relation name, arity) pairs used by `q` and `D`. Such a set is a valid schema only
   if every relation name occurs with a single arity and every arity is positive
   (`OverCommonSchema`). **`count` is 0 on inputs that violate this condition.**
3. **Acyclicity is an input restriction.** The problem is restricted to `q ∈ ACQ`, so
   **`count` is 0 when the query is not acyclic.** "Tree" is Mathlib's
   `SimpleGraph.IsTree` on the vertex type `atoms(q)`. The "unique simple path between
   `α, α'`" is expressed by quantifying over all walks from `α` to `α'` that are paths
   (`Walk.IsPath`). In a tree there is exactly one such path, so the two formulations
   agree.
4. **Atoms as a set, and the empty query.** The query is given as a list of atoms, but
   `atoms(q)` is its underlying *set* (`List.toFinset`). Repeated atoms therefore form a
   single vertex of the join tree. They change neither the semantics nor the acyclicity.
   Mathlib's trees are connected and so have at least one vertex. As a result, a query with
   no atoms has no join tree, is not counted as an ACQ, and gets `count = 0`. (The paper
   writes "a conjunction of atoms" and does not discuss the empty conjunction.)
5. **Homomorphisms.** `Satisfies D q` quantifies over maps
   `h : vars(q) → const(D)` and extends them by the identity on constants. This is the
   paper's `h : term(q) → term(D)` with `h(c) = c` on `const(q)`, where `term(D) = const(D)`
   because databases contain no variables. With this formulation, a constant of `q` that
   does not occur in `D` makes `D ⊨ q` fail, exactly as in the paper.
6. **Minimal supports.** The definition follows the paper's general definition for monotone
   queries: `S ⊆ D`, `S ⊨ q`, and no proper subset of `S` satisfies `q`. The paper's
   `MS_q(D)` (and so the count) is taken with respect to the plain database `D`.
   `eval-#^fms` takes an unpartitioned database `D`, so endogenous and exogenous facts play
   no role here.
7. **Decidability.** `count` must compile, so every predicate has a `Decidable` instance.
   Each instance is obtained with `decidable_of_iff` from an equivalent bounded
   formulation, and each equivalence is proved in Lean. The definitions themselves keep the
   paper's formulation:
   - subsets are bounded by `powerset`;
   - trees are characterized as connected graphs with `|V| − 1` edges;
   - simple paths are enumerated with Mathlib's `Fintype (G.Path u v)`;
   - candidate trees are given by their finite edge sets.

   These instances only affect how `count` is computed, not the value it defines.
8. **Size.** Every number is measured by the length of its binary representation, at least
   1 (`numSize n = max 1 (Nat.size n)`). This applies to the number `k`, which the paper
   does not say is given in unary, so it is binary. It also applies to every relation name
   and every constant or variable name. The size of an instance is:
   - the binary length of `k`;
   - plus, for every atom of the query (counted as listed), the length of its relation name
     plus, for each argument, 1 (a tag for variable/constant) plus the length of its name;
   - plus, for every fact of `D`, the length of its relation name plus the lengths of its
     constants.

   This is the length, up to a constant factor, of a standard textual encoding of
   `(q, k, D)`.
