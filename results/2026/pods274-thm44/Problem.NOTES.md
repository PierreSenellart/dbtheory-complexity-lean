# Notes on Problem.lean

Formalized result: Theorem 4.4 of "A Unifying Algorithm for Hierarchical Queries"
("For any non-hierarchical SJF-BCQ Q, the Bag-Set Maximization Decision problem for Q is
NP-complete"). Definitions 4.1 and 4.2 and the preliminaries of Section 3 read the same in
the published version and the full version.

## What each definition formalizes

| Lean | Paper |
|---|---|
| `Query`, `Query.Atom`, `Query.atomVars` | A Boolean conjunctive query `Q() :- ⋀_{R(X) ∈ at(Q)} R(X)` (Eq. (12)), self-join-free (Section 3): an atom `R(X)` is a relation symbol with a *set* of variables `X`. |
| `Query.vars` | `vars(Q) = ⋃_{R(X) ∈ at(Q)} X` (Section 3). |
| `Query.atomsOf` | `at(Y) = {R(X) ∈ at(Q) | Y ∈ X}` (Section 3). |
| `Query.IsHierarchical` | Hierarchical SJF-BCQ (Introduction): for every two variables `X`, `Y` of `Q`, `at(X) ⊆ at(Y)`, `at(Y) ⊆ at(X)` or `at(X) ∩ at(Y) = ∅`. |
| `IsTupleOver` | A tuple over a variable set `X` is a function `x : X → Dom` (Section 3). |
| `restrict` | The restriction `x(Y)` of a tuple to `Y ⊆ X` (Section 3). |
| `Fact`, `IsFactFor` | A fact over schema `S` is `R(x)` with `R(X) ∈ S` and `x ∈ Dom^X` (Section 3). |
| `Database`, `IsDatabaseFor` | A database instance over `S` is a set of facts over `S`; a database instance for `Q` is one over schema `at(Q)` (Section 3). |
| `IsSatisfyingAssignment`, `bagSetValue` | The value `Q(D)` under bag-set semantics: the number of distinct satisfying assignments of `Q` over the set database `D` (Introduction, "bag-set semantics"). |
| `IsValidRepair` | Valid repair (Definition 4.1): `D ⊆ D' ⊆ D ∪ Dr` and `cost(D, D') = |D' \ D| ≤ θ`. |
| `Param` | The fixed query parameter of Definitions 4.1/4.2, restricted as in Theorem 4.4 to non-hierarchical SJF-BCQs. |
| `Instance` | The input `(D, Dr, θ, τ)` of Bag-Set Maximization Decision (Definition 4.2 = the inputs `(D, Dr, θ)` of Definition 4.1 plus `τ ∈ ℕ`). |
| `numBits`, `factSize`, `databaseSize`, `size` | Standard encoding length of the input (see below). |
| `IsYes` | Definition 4.2: decide whether the maximum of `Q(D')` over all valid repairs `D'` of `D` is at least `τ`. |

## Modeling choices

* **Domain and variables.** `Dom` is the paper's "countably infinite domain"; it is taken
  to be `ℕ`. Variables are also named by natural numbers.
* **Relation symbols / self-join-freeness.** A query is a list of variable sets; the
  relation symbol of the `i`-th atom is `i`. Since a SJF-BCQ has pairwise distinct relation
  symbols, the atoms are in bijection with their relation symbols, and naming the symbols
  `0, …, m-1` loses nothing. Self-join-freeness therefore holds by construction. Atoms with
  equal variable sets are allowed (they are distinct atoms with distinct symbols), as are
  nullary atoms `R()`. The paper does not impose a variable order inside an atom
  (`X` is a set), so neither does the formalization.
* **Tuples and facts.** A tuple `x : X → Dom` is represented by its graph, a finite set of
  (variable, value) pairs; this representation is canonical, so a set of facts is exactly a
  set in the paper's sense (no fact can occur twice under different representations). A
  fact `R_i(x)` is the pair `(i, graph of x)`.
* **Instances not over the schema of `Q`.** `Instance` does not depend on the query, so it
  may contain "facts" whose relation index is not an atom of `Q`, or whose tuple is not a
  function on the variables of that atom. The paper only considers database instances for
  `Q` (over schema `at(Q)`), for both `D` and `Dr`. This condition is placed in `IsYes`
  (`IsDatabaseFor P.1 I.D ∧ IsDatabaseFor P.1 I.Dr`): an input violating it is a
  no-instance.
* **`θ` and `τ`.** Definition 4.1 says `θ` is a natural number and Definition 4.2 says
  `τ ∈ ℕ`; both are therefore of type `ℕ`, zero included. (The introduction informally
  speaks of positive integers; the formal definitions are followed.) The paper does not say
  they are given in unary, so they are counted in binary in `size`.
* **The maximum.** Definition 4.2 asks whether the *maximum* of `Q(D')` over valid repairs
  is at least `τ`. The set of valid repairs is finite (all lie between `D` and `D ∪ Dr`) and
  nonempty (`D` itself is valid), so the maximum exists and "maximum ≥ τ" is equivalent to
  "some valid repair `D'` has `Q(D') ≥ τ`", the form the paper itself uses for the
  underlying decision problem (Introduction, and statement (2) in the proof of
  Theorem 4.4). `IsYes` uses this existential form. Repairs `D'` range over all finite sets
  of facts; the condition `D' ⊆ D ∪ Dr` makes them sets of facts for `Q` whenever `D` and
  `Dr` are.
* **Bag-set value.** `Q(D)` is the cardinality (`Set.ncard`) of the set of graphs of tuples
  `w` over `vars(Q)` such that, for every atom `R_i(X_i)`, the fact `R_i(w(X_i))` is in `D`.
  Values are not restricted to an active domain; since every variable of `Q` occurs in some
  atom, every satisfying assignment only uses values from `D`, so this set is finite. When
  `vars(Q) = ∅` there is exactly one candidate assignment (the empty tuple).
* **Hierarchical.** The quantification "for every two variables `X` and `Y` occurring in
  `Q`" ranges over `vars(Q)`; taking `X = Y` is harmless since the condition then holds
  trivially. `Param` is the subtype of queries that are not hierarchical.
* **Size.** The textbook encoding length of the input: each fact contributes the binary
  length of its relation symbol plus the binary lengths of every (variable, value) pair of
  its tuple; each database contributes the sum over its facts; `θ` and `τ` contribute their
  binary lengths. `numBits n` is the number of binary digits of `n`, with `0` counted as one
  digit. The variable names in a fact are fixed by the query (the parameter), so including
  them changes the size of a well-formed instance by at most a constant factor. (The paper's
  `|D|`, the number of facts, is a different quantity: it is the database size used in the
  paper's statements, not the encoding length of the input.)
