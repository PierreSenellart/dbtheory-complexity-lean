# Notes on `Problem.lean`

The problem formalized is `eval-#ms_ACQ` from Bienvenu, Figueira, Lafourcade, *Shapley
Revisited: Tractable Responsibility Measures for Query Answers* (PODS 2025), Theorem 6.3
(full version: Theorem 30, Section 7), with the query as part of the input and with
constant-free queries. Paper references below are to the PODS version (`paper.txt`), with the
full version (`full-version.txt`) as backup.

The problem: given a Boolean acyclic conjunctive query `q` and a database `D`, compute
`#ms_q(D)`, the total number of minimal supports of `q` that are subsets of `D`
(Section 5 of the PODS version, before Lemma 5.5 (full version: before Lemma 25): "`eval-#ms_q` of evaluating `#ms_q`, i.e., counting, for the
given database D, the total number of minimal supports of q in D"; for a class `C`,
`eval-#ms_C` takes the query `q ∈ C` as input too, as for `eval-#fms_C`).

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `Atom` | relational atom `R(t)` (Section 2, Preliminaries); a fact is an atom with only constants. |
| `Schema` | relational schema: finite set of relation names, each with a positive arity (Section 2). |
| `Query` | Boolean CQ `q = ∃x φ`, `φ` a conjunction of atoms, `x = vars(φ)` (Section 2); constant-free as required by the task. |
| `Database` | database: finite set of facts over the schema (Section 2). |
| `Instance` | input of `eval-#ms_ACQ`: the query and the database (and the schema they are over). |
| `AtomOver`, `WellFormed` | "atom over a schema Σ": `R ∈ Σ` and `t` has the arity of `R`; schema arities positive (Section 2). |
| `Satisfies q D` | `D ⊨ q`: existence of a homomorphism `h : term(q) → term(D)` with `R(h(t)) ∈ D` for every atom `R(t)` of `q` (Section 2; condition (ii) on constants is vacuous since `q` has none). |
| `IsMinimalSupport q S` | minimal support: `S ⊨ q` and `S` properly contains no other support (Section 2). |
| `minimalSupports q D` | `MS_q(D)`: the minimal supports for `q` that are subsets of `D` (Section 2). |
| `atoms`, `atomVars` | `atoms(q)` and `vars(α)` (Section 2). |
| `IsJoinTree`, `IsAcyclic` | ACQ: there is a tree whose vertices are `atoms(q)` such that `vars(α) ∩ vars(α') ⊆ vars(β)` whenever `β` lies on the unique simple path between `α` and `α'` (Section 2). |
| `count` | `#ms_q(D) = |MS_q(D)|`. |
| `size` | standard size of the input (see below). |

The auxiliary declarations `queryVars`, `dbConsts`, `extendMap`, `graphOfEdges`, the theorems
`satisfies_iff_finite`, `isJoinTree_iff_finite`, `exists_joinTree_iff` and the `Decidable`
instances are only there to make `count` computable (the acceptance check requires a
computable `count`). The definitions `Satisfies`, `IsMinimalSupport`, `IsJoinTree` and
`IsAcyclic` are stated as in the paper (homomorphisms as arbitrary maps `ℕ → ℕ`, Mathlib's
`SimpleGraph.IsTree`, all simple paths `Walk.IsPath`); the decision procedures are proved
equivalent to them in Lean, so they do not change the meaning of `count`.

## Modeling choices

* **Encoding of symbols.** Relation names are `0, …, k-1`, where `k` is the length of the
  schema list and `schema[i]` is the arity of relation `i`. Constants and variables are natural
  numbers (the two kinds are distinguished by where they occur: queries contain only
  variables, databases only constants).
* **No constants in queries.** As required, the query type contains only variables, so every
  query is constant-free. Consequently a homomorphism is just a map from variables to
  constants, which is modeled as a function `ℕ → ℕ` (only its values on `vars(q)` matter).
* **Schema in the input.** The paper does not say how the schema is given; the instance
  carries it explicitly as a list of arities, so that "atoms over Σ" with fixed arities can be
  checked. Instances where an arity is `0`, or where a query atom or database fact uses an
  unknown relation name or a tuple of the wrong length, are not valid inputs: `count` is `0` on
  them.
* **Restriction to ACQs.** The problem is restricted to acyclic queries; on an instance whose
  query is not acyclic, `count` is `0`.
* **Query as a list, database as a set.** The query is the list of the atoms of its conjunction;
  repeated atoms do not change `atoms(q)` (a set) nor the semantics. The database is a
  `Finset` of facts, as in the paper ("a finite set of facts").
* **Trees.** "Tree" is Mathlib's `SimpleGraph.IsTree` (connected and acyclic; in particular
  nonempty) on the vertex set `atoms(q)`. "β lies on the unique simple path between α and α'"
  is rendered as "β is on the support of some/every path (`Walk.IsPath`) from α to α'"; in a
  tree there is exactly one such path, so quantifying over all of them is the same.
* **Empty query.** A query with no atoms has an empty `atoms(q)`, on which there is no tree
  (Mathlib trees are nonempty), so it is not acyclic and `count` is `0` on it. The paper does
  not discuss the empty conjunction.
* **Size.** `bitLength n = ⌊log₂ n⌋ + 1` (1 for `0`) is the length of the binary representation
  of `n`. The size of an atom/fact `R(t₁,…,tₖ)` is `1 + bitLength R + Σ bitLength tᵢ`; the size
  of the instance is the sum of the bit lengths of the schema arities plus the sizes of all
  query atoms (with repetitions, as listed) and all database facts. The paper does not fix an
  encoding; this is the usual textbook measure, linearly related to the length of any
  reasonable binary encoding of the input.
