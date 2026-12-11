# Notes on `Problem.lean`

Source: Standke and Kimelfeld, *Tractability Frontiers of the Shapley Value for Aggregate
Conjunctive Queries*, Corollary 7.2. Section numbers refer to `paper/full-version.txt`; the
published version, `paper/paper.txt`, has the same definitions except for the one quantile
difference noted below.

## The value and its encoding as a natural number

The problem asks for `Shapley(f, A)[D]`. With rational constants (see below) this is a
rational number, and it can be negative. `count` returns

    encodeRat(v) = Nat.pair (encodeInt p) q,   where v = p/q in lowest terms, q > 0,
    encodeInt(z) = 2z if z ≥ 0,  2|z| − 1 if z < 0,
    Nat.pair a b = if a < b then b·b + a else a·a + a + b   (Mathlib's `Nat.pair`).

**Polynomial-time transformation, in both directions.**
- From the value `v` to the number: compute `p` and `q` in lowest terms (gcd), apply
  `encodeInt`, then `Nat.pair`. This takes a constant number of arithmetic operations.
- From the number `n` to the value: compute `(a, q) = Nat.unpair n` (an integer square root
  `s = ⌊√n⌋`; then `(n − s², s)` if `n − s² < s`, and `(s, n − s² − s)` otherwise). Then set
  `p = a/2` if `a` is even and `p = −(a+1)/2` if `a` is odd, and return `v = p/q`.

Both maps run in time polynomial in the bit length, and `encodeRat` is injective, so the
number and the value determine each other. `encodeRat v` is never 0, because `q ≥ 1`. This
is why `count = 0` can mark invalid instances (next section).

## Declarations

| Lean | Paper |
|---|---|
| `Const := ℚ` | the domain `Const` of constants (§2, "Relational databases"); see the modeling choices |
| `Fact`, `Fact.Over` | a fact `R(a₁,…,a_k)` over a schema `S`, with `R/k ∈ S` |
| `Schema`, `Schema.WellFormed` | a database schema: a finite set of relation schemas `R/k` with distinct names |
| `Term`, `Atom`, `CQ` | a conjunctive query `Q(x⃗) ← R₁(z⃗₁),…,R_q(z⃗_q)`. Here `x⃗` is a sequence of variables, and the `z⃗_j` contain variables and constants (§2, "Conjunctive queries") |
| `CQ.vars`, `CQ.atomsOf` | `vars(Q)` and `atoms(Q, x)` |
| `CQ.HierarchicalWrt`, `CQ.AllHierarchical` | "hierarchical w.r.t. a set `V`" (conditions (a)/(b)/(c)), and "all-hierarchical" (w.r.t. `vars(Q)`) (§2, "Hierarchical CQs") |
| `CQ.NoSelfJoins` | no relation symbol is repeated in the body |
| `CQ.Over` | the CQ is over the schema `S` (each atom has the arity of its relation) |
| `CQ.Safe` | every head variable occurs in the body (see the modeling choices) |
| `Atom.ground`, `CQ.homs`, `CQ.answers` | homomorphisms `Hom(Q, D)` and `Q(D) = {h(x⃗) \| h ∈ Hom(Q,D)}`, a set of tuples |
| `Agg`, `Agg.WellFormed`, `Agg.eval` | the aggregation functions `Min`, `Max`, `Avg`, `Qnt_q` with `q ∈ (0,1)`, and the convention `α(∅) = 0` (§2, "Aggregate queries") |
| `Param` | the fixed AggCQ `A = α ∘ τ^i_id ∘ Q` of Corollary 7.2, with its schema `S`. It requires `α ∈ {Min, Max, Avg, Qnt_q}`, `Q` without self-joins, `Q` not all-hierarchical, and `1 ≤ i ≤ ar(Q)` |
| `Param.bag` | the bag `{{τ^i_id(t⃗) \| t⃗ ∈ Q(D)}}`, where `τ^i_id(a₁,…,a_k) = a_i` (Equation (2)) |
| `Param.eval` | `A(D) = α({{τ(t⃗) \| t⃗ ∈ Q(D)}})` |
| `Param.shapley` | `Shapley(f, A)[D]`: Equation (1), with players `P = Dⁿ` and utility `ν(C) = A(C ∪ Dˣ) − A(Dˣ)` (§2, "Shapley value for AggCQs") |
| `Instance`, `Instance.Valid` | the input: a database `D = Dⁿ ∪ Dˣ` (endogenous and exogenous facts, disjoint, over `S`) and a fact `f ∈ Dⁿ` |
| `size` | the size of the encoding of `D` and `f` |
| `count` | `encodeRat (Shapley(f, A)[D])` on valid instances, and `0` otherwise |

## Modeling choices

1. **Constants are rational numbers.** The paper uses an abstract infinite domain `Const`
   and applies `τ^i_id` "assuming that the relevant Const value is a number", with numbers in
   `ℝ`. An instance must be finite data, so every constant is a rational number. Rationals are
   the finitely representable numbers, and they keep the value rational. Non-numeric constants
   can be renamed injectively to numbers; this does not change `Q(D)` up to that renaming.
   Constants that occur in the query (inside `Param`) are also rationals.
2. **Relation names and variables** are natural numbers. The schema is a list of pairs
   `(name, arity)` with distinct names (`Schema.WellFormed`). The schema is part of the fixed
   part `Param`, because the paper fixes it ("For a fixed schema S and aggregate query A").
3. **Safety.** The paper requires `Q(D)` to be a finite relation, which forces every head
   variable to occur in the body. `Param` requires this (`query_safe`). Under this
   condition, `CQ.answers` enumerates assignments of the body variables over the active domain
   of `D`. This computes exactly `{h(x⃗) | h ∈ Hom(Q, D)}`, because a homomorphism maps every
   body variable to a constant of some fact of `D`. Head variables may repeat, as the paper
   allows (`x⃗` is a sequence).
4. **Atoms.** `atoms(Q, x)` is the set of body atoms in which `x` occurs. Because there are
   no self-joins, distinct atoms have distinct relation names, so this set is unambiguous.
5. **Index `i`.** `Param.idx` is 0-based: `idx = i − 1`, with `idx < ar(Q) = |x⃗|`.
6. **Quantile.** The full version says "`x_i` is the `i`-th largest value of `B`". The
   published version says "the `i`-th element of `B` when the elements are sorted by
   increasing order". The full version's own algorithm (§5, "`a` is the `i`-th smallest
   element") and Lemma D.4 also use increasing order. I follow the published version:
   `Qnt_q(B) = ½(x_⌈q|B|⌉ + x_⌊q|B|+1⌋)`, with `x` the bag sorted increasingly and 1-based
   indices. The quantile parameter `q` is a rational in `(0, 1)`, as in Theorem 5.1 and
   Lemma 5.4 (`q ∈ (0,1)_ℚ`).
7. **Bags.** `Q(D)` is a set of tuples, so the bag `{{τ(t⃗) | t⃗ ∈ Q(D)}}` has one occurrence
   per distinct answer tuple. Several answers may share the same `i`-th component.
   `Avg(B) = (Σ B)/|B|`. `Min` and `Max` are the least and greatest elements. Every
   aggregation function is `0` on the empty bag, following the paper's convention `α(∅) = 0`.
8. **Restrictions on the fixed part** (no self-joins, not all-hierarchical, schema
   well-formedness, `Q` over `S`, safety, `i` in range, `q ∈ (0,1)`) are proof fields of
   `Param`, because the paper restricts the fixed part in this way.
9. **Restrictions on the measured part.** An `Instance` carries data only:
   - lists `endo` (`Dⁿ`) and `exo` (`Dˣ`) of facts;
   - the fact `f`.

   Databases are sets, so each list is turned into a finite set (repetitions are
   irrelevant). `count` is `0` unless all of the following hold (`Instance.Valid`):
   - every fact of `Dⁿ`, `Dˣ` and `f` is over the schema `S`;
   - `Dⁿ ∩ Dˣ = ∅`;
   - `f ∈ Dⁿ`.

   Because `encodeRat` never returns `0`, this convention does not collide with any genuine
   value.
10. **Size.**
    - A rational `p/q` (lowest terms) costs `1 + |bin(|p|)| + |bin(q)|`, where
      `|bin(n)| = Nat.size n` is the binary length.
    - A fact `R(a₁,…,a_k)` costs `1 + |bin(R)| + Σ size(a_j)`.
    - The size of an instance is the sum of the sizes of all listed facts (`Dⁿ`, `Dˣ` and `f`).

    The paper gives no unary numbers, so all numbers are counted in binary.
11. **Computability.** `count` is computable, but nothing beyond its value is intended.
