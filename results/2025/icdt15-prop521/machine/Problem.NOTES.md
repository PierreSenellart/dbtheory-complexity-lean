# Notes on Problem.lean

Formalized result: Proposition 5.21 of the published paper (ICDT 2025, `paper.txt`):
"testing sdi-dist(q, q′) ≤ 1/k (on input CQs q, q′ and natural number k ≥ 0 in unary)
is NP-hard". The decision problem is this test. The paper also calls this "computing
sdi-dist", but the problem defined here is the test `sdi-dist(q, q′) ≤ 1/k` given in the
statement. sdi-dist is the published definition (Definition 5.17, `1/n`). The full
version's variant (Definition 5.19, `1/(n+1)`, with `k ≥ 1`) is **not** used.

## Definitions and their sources in the paper

| Lean | Paper |
|---|---|
| `Atom` | relational atom `R(x₁,…,xₙ)` using a relation symbol and no constants (Sect. 2, "conjunctive queries") |
| `CQ`, `CQ.head`, `CQ.body` | k-ary CQ `q(x) :- α₁,…,αₙ`, where `x` is a sequence of variables (Sect. 2) |
| `CQ.arity` | arity k of a query (Sect. 2) |
| `CQ.numAtoms` | size `|q|` = number of atoms (Sect. 2). Not used by `IsYes`; included for reference |
| `CQ.Safe` | safety condition: every answer variable occurs in some atom (Sect. 2) |
| `Fact`, `DB` | database instance: a finite set of facts `R(a₁,…,aₙ)` (Sect. 2) |
| `CQ.eval` | query output `q(I)` ("defined as usual", Sect. 2): the tuples `h(x)` for the homomorphisms `h` from the body into `I` |
| `FactOverSchema`, `DBOverSchema` | "database instance over S" (Sect. 2) |
| `ConsistentArities`, `WellFormed` | CQs over a schema S, where each relation symbol has a fixed arity; q, q′ of the same arity (Def. 5.1: distance metrics are defined on pairs of CQs of the same arity) |
| `Distinguishes` | instance `I` with `q₁(I) ≠ q₂(I)` (Def. 5.17) |
| `sdiDist` | Definition 5.17: `sdi-dist(q₁,q₂) = 1/n`, where n is the number of facts of a smallest such I, or 0 if no such I exists |
| `Instance` | input of Prop. 5.21: CQs q, q′ and a natural number k |
| `size` | encoding length of the input, with k in unary |
| `IsYes` | `sdi-dist(q, q′) ≤ 1/k`, together with well-formedness of the input |

## Modeling choices

1. **Encoding of symbols.** Relation symbols, variables, and database values are all
   natural numbers. Database values form the countably infinite domain ℕ. This loses
   nothing: query answers are preserved under renaming of values, and every finite
   instance can be renamed into ℕ.
2. **Schema.** The paper does not give the schema as a separate input. Here the schema
   `S` is the set of relation symbols that occur in `q` or `q′`, each with the arity it
   is used with. The input is required (in `IsYes`, through `ConsistentArities`) to use
   each relation symbol with a single arity in both queries. The instances whose size is
   minimized are the instances over this `S`. Facts over other relation symbols could
   only make an instance larger without changing the answers, so this choice does not
   affect the minimum.
3. **Input restrictions go into `IsYes`.** The paper assumes the following about its
   inputs: they are CQs (safe), they are over a common schema with consistent arities,
   and they have the same arity (Def. 5.1). `Instance` carries raw data only. An input
   that breaks any of these conditions is a **no-instance** (`WellFormed` is a conjunct
   of `IsYes`).
4. **Representation of a CQ.** The answer variables form a list, so a variable may
   repeat, as in the paper's example `q(x, x)`. The body is a list of atoms, and
   duplicate atoms are allowed; they do not change the semantics.
5. **Query output.** `q(I)` is the set of tuples `h(x₁,…,x_k)` over all maps `h` from
   variables to values that send every atom to a fact of `I`. Under safety, these tuples
   automatically lie in `adom(I)^k`, as the paper requires. For a Boolean query, `q(I)`
   is either `{()}` (written `{[]}`) or `∅`.
6. **Division by zero (`1/0`).** The published definition is `1/n`, and the published
   proposition allows `k = 0`. Both `1/n` with `n = 0` and `1/k` with `k = 0` are
   undefined in the paper. The full version, footnote 6, says that in the conference
   version "sdi-dist was defined as 1/n, which is undefined in this corner case". The
   value is taken in `ℝ≥0∞` (`ENNReal`), where `0⁻¹ = ∞`. Consequences:
   - For `k = 0`, every well-formed input is a yes-instance.
   - If the smallest distinguishing instance is empty (`n = 0`), the input is a
     yes-instance only when `k = 0`.
   - In all other cases, the test agrees with the paper's real-valued test: either no
     distinguishing instance exists (distance 0), or `1/n ≤ 1/k` with `n, k ≥ 1`.

   Equivalently, an input is a yes-instance iff `q` and `q′` agree on every instance
   over `S` with fewer than `k` facts.
7. **Size.** The size counts:
   - each number in a query (relation symbol or variable) by the length of its binary
     representation, at least 1;
   - one unit per list element, atom, and query as a separator;
   - `k` in unary, as stated in Prop. 5.21.
