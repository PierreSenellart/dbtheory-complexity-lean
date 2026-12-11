# Notes on `Problem.lean`

Problem formalized: Corollary 5 of Marcinkowski & Ostropolski-Nalewaja, *Bag Semantics
Query Containment: The CQ vs. UCQ Case and Other Stories*: given Boolean CQs `γ_s`,
`γ_b`, each with at most one inequality, does `γ_s ≤∀ γ_b` hold?

## Definitions and their counterparts in the paper

| Lean | Paper |
|---|---|
| `Term` | variables and constants that may appear in queries (§2, §4.1: constants are allowed in the signature, all queries are Boolean) |
| `Atom` | atomic formula `R(t₁,…,tₖ)` over a relational signature |
| `CQ` | Boolean conjunctive query with inequalities (CQ≠); the variables are implicitly existentially quantified (§2: "We never explicitly write the existential quantifiers") |
| `CQ.vars` | `var(Φ)`, the set of all variables appearing in the query (§2) |
| `Struct` | a "structure": a finite relational structure over a signature with constants (§2) |
| `Struct.dom` | `V(D)`, the set of vertices of `D` |
| `CQ.Sat`, `CQ.count` | `ϕ ➋ D = |Hom(ϕ, D)|`: number of maps `h : var(ϕ) → V(D)` that are homomorphisms from the canonical structure of `ϕ` to `D` (§2); for a CQ≠ the inequalities must also hold under `h` |
| `BagContained` | `Ψ_s ≤∀ Ψ_b`: `Ψ_s ➋ D ≤ Ψ_b ➋ D` for each structure `D` (§2) |
| `Instance` | the pair (`γ_s`, `γ_b`) of Corollary 5 |
| `Instance.WellFormed` | the queries are over one relational schema (each relation symbol has a fixed arity) |
| `size` | textbook size of the two queries |
| `IsYes` | the question of Corollary 5, together with its input restrictions |

## Modeling choices

1. **Input restrictions in `IsYes`.** The restriction "each of them with at most one
   inequality" is not built into the type: each `CQ` has a list of inequalities, and
   `IsYes` requires both lists to have length ≤ 1. Likewise, `IsYes` requires that
   every relation symbol be used with the same arity in all atoms of both queries
   (`Instance.WellFormed`), since the paper's queries are over a schema. Inputs
   violating either condition are no-instances.
2. **Names.** Relation symbols, variables and constants are named by natural numbers.
   The special constants ♂, ♀ of the paper are ordinary constants here; `≤∀` (unlike
   `≤nt∀`) imposes no condition on them.
3. **Structures.** A structure has a finite universe `dom ⊆ ℕ` (every finite
   structure is isomorphic to one of this form), a finite set of facts (relation
   symbol, tuple of elements of `dom`), and an interpretation of every constant
   symbol by an element of `dom`. Constants need not be interpreted by distinct
   elements (the paper's non-triviality `♂ ≠ ♀` is an extra condition, used only for
   `≤nt∀`). Facts are bag-free (a set of facts), matching the paper's bag-set
   semantics (§2: "our input structures are not multi-structures").
4. **Active domain.** The paper says `V(D)` is the active domain of `D`. We take
   `V(D)` to be the universe `dom` of the structure, which contains all elements
   occurring in facts and all constant interpretations. The facts of a structure may
   use relation symbols that do not occur in the queries (the paper freely uses
   structures over extended signatures, e.g. `Σ⁺`), and such facts do not change any
   count `ϕ ➋ D`; so every element of `dom` can be made to occur in a fact, and the
   quantification over structures is the same as over structures whose universe is
   their active domain. The universe is nonempty because every constant symbol is
   interpreted in it (the paper's signatures contain constants).
5. **Homomorphism count.** `CQ.count q D` is `Nat.card` of the set of maps
   `h : var(q) → dom` such that every atom of `q`, with variables replaced by their
   `h`-images and constants by their interpretations, is a fact of `D`, and the two
   sides of every inequality get distinct values. Variables that occur only in
   inequalities are in `var(q)` and range over `V(D)`, as in the paper's definition
   via the canonical structure (whose vertices are all variables and constants
   occurring in the query). The auxiliary `extend` only turns `h` into a total
   valuation; its default value is never used, since every variable of `q` is in
   `var(q)`.
6. **Size.** Each natural-number name counts by the length of its binary
   representation (`max 1 (Nat.size n)`); each term costs one extra symbol for its
   variable/constant tag, each inequality one extra symbol, each query one extra
   symbol, and an atom costs its relation name plus its arguments. The size of an
   instance is the sum of the sizes of the two queries.
