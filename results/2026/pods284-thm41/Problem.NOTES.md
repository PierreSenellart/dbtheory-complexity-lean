# Notes on `Problem.lean`

Source: Standke and Kimelfeld, *Tractability Frontiers of the Shapley Value for
Aggregate Conjunctive Queries*, Theorem 4.1 (2). The problem is: for a fixed schema `S`,
a fixed CQ `Q` without self-joins that is not all-hierarchical, a fixed
`α ∈ {Min, Max, CDist}` and a fixed localized value function `τ`, given a database
`D = Dⁿ ∪ Dˣ` and a fact `f ∈ Dⁿ`, compute `Shapley(f, α ∘ τ ∘ Q)[D]`.
Section numbers below refer to the full version (`paper/full-version.txt`).

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `Fact` | A fact `R(a₁,…,aₖ)` (Sec. 2, "Relational databases"). |
| `Database` (`Finset Fact`) | A database, identified with its set of facts (Sec. 2). |
| `Schema`, `Schema.WellFormed` | A database schema: a finite set of relation schemas `R/k` with distinct names (Sec. 2). |
| `Fact.IsOver`, `Database.IsOver` | A fact over `S` and a database over `S` (Sec. 2). |
| `Term`, `Atom`, `CQ` | A CQ `Q(x⃗) ← R₁(z⃗₁),…,R_q(z⃗_q)`; `z⃗ⱼ` holds variables and constants, `x⃗` holds variables (Sec. 2, "Conjunctive queries"). |
| `CQ.arity` | `ar(Q)`, the length of `x⃗`. |
| `CQ.vars`, `CQ.bodyVars` | `vars(Q)`, which are the variables in `x⃗` or in some `z⃗ⱼ`, and the variables of the body. |
| `CQ.SelfJoinFree` | "without self-joins": no relation symbol is repeated in the body (Sec. 2). |
| `CQ.Safe` | Every head variable occurs in the body (see the modeling choices). |
| `CQ.IsOver` | Every atom `R(z⃗)` uses a relation `R/|z⃗|` of `S`. |
| `CQ.atomsOf` | `atoms(Q, x)` (Sec. 2). |
| `CQ.HierarchicalWrt`, `CQ.AllHierarchical` | Hierarchical w.r.t. a set `V` of variables, and all-hierarchical, meaning hierarchical w.r.t. `vars(Q)` (Sec. 2, "Hierarchical CQs"). |
| `CQ.evalTerm`, `CQ.atomImage`, `CQ.IsHom`, `CQ.headImage` | A homomorphism `h ∈ Hom(Q, D)`, `h(z⃗)`, and `h(x⃗)` (Sec. 2). |
| `CQ.eval` | `Q(D) := {h(x⃗) ∣ h ∈ Hom(Q, D)}`. Lemma `CQ.mem_eval` proves that, for a safe CQ, membership in `CQ.eval` is exactly this definition. |
| `LocalizedOn`, `Localized` | `τ` is localized on an atom `R(z⃗)` of `Q`: for all databases `D₁, D₂` and `h₁ ∈ Hom(Q,D₁)`, `h₂ ∈ Hom(Q,D₂)`, `h₁(z⃗) = h₂(z⃗)` implies `τ(h₁(x⃗)) = τ(h₂(x⃗))` (Sec. 2, "Aggregate queries"). "Localized" means localized on some atom of `Q`. |
| `AggFn`, `AggFn.apply` | The aggregate functions Min, Max and CDist on finite bags (Sec. 2), with the paper's convention `α(∅) = 0`. |
| `aggQuery` | `A(D) = α({{τ(t⃗) ∣ t⃗ ∈ Q(D)}})` for `A = α ∘ τ ∘ Q`. The bag is the `Multiset` image of the set `Q(D)` under `τ`. |
| `shapley` | Equation (1) applied to the game with players `P = Dⁿ` and utility `ν(C) = A(C ∪ Dˣ) − A(Dˣ)` (Sec. 2, "Shapley value for AggCQs"). The coefficient is `|C|!(|P|−|C|−1)!/|P|!`. |
| `encodeInt`, `encodeRat` | The encoding of the rational output as a natural number (see below). |
| `HardCQ` | A CQ without self-joins that is not all-hierarchical, which is the hypothesis of item (2). It is also required to be safe. |
| `Case` | `HardCQ × AggFn`: one case for each pair (`Q` without self-joins and not all-hierarchical, `α ∈ {Min, Max, CDist}`). |
| `Param` | The fixed part: the schema `S`, the CQ `Q` (a `HardCQ` over `S`), `α`, and a localized `τ`. |
| `caseOf` | Projects a `Param` to its pair `(Q, α)`. |
| `Instance` | The measured part: the endogenous facts `Dⁿ`, the exogenous facts `Dˣ`, and the fact `f`. |
| `size` | The total size of the facts of `Dⁿ`, `Dˣ` and of `f`, with numbers in binary. |
| `Instance.Valid` | The paper's restrictions on the input: `Dⁿ` and `Dˣ` are disjoint databases over `S`, and `f ∈ Dⁿ`. |
| `shapleyValue` | `Shapley(f, α ∘ τ ∘ Q)[Dⁿ ∪ Dˣ]`. |
| `count` | `encodeRat (shapleyValue p I)` on a valid instance, and `0` otherwise. |

## Output encoding (rational ↔ natural number)

The Shapley value is a rational number `r`. Write it in lowest terms as `r = p/q`, with
`p ∈ ℤ` and `q ≥ 1` (Lean's `Rat.num`/`Rat.den`). Then `count` returns
`encodeRat r = Nat.pair (encodeInt p) q`, where:

- `encodeInt` maps `n ≥ 0` to `2n` and `−(n+1)` to `2n+1`;
- `Nat.pair a b = b² + a` if `a < b`, and `a² + a + b` otherwise.

Both directions run in polynomial time:

- **Encoding.** Reduce `p/q` with one gcd computation, then do a few multiplications and
  additions.
- **Decoding.** Given `n`, compute `s = ⌊√n⌋` (`Nat.unpair`), so that
  `(a, b) = (n − s², s)` if `n − s² < s`, and `(s, n − s² − s)` otherwise. Then
  `p = a/2` if `a` is even, `p = −(a+1)/2` if `a` is odd, and `q = b`.

The map is injective on `ℚ`. Since `q ≥ 1`, `encodeRat r ≥ 1` for every `r`, so the value
`0` that `count` returns on invalid instances is never the code of a Shapley value. For
example, `encodeRat 0 = 1` and `encodeRat (1/3) = 11`.

## Modeling choices

1. **Constants, variables, relation names.** The infinite domain `Const` is `ℕ`. Variables
   and relation names are also natural numbers. Constants in the database are written in
   binary.

2. **Rational values for τ.** The paper allows `τ : Const^k → ℝ`. Here `τ` takes values in
   `ℚ` (`τ : (Fin ar(Q) → ℕ) → ℚ`), so that the Shapley value is rational and can be
   encoded by a natural number, as the task requires. With real-valued `τ` the output would
   in general not be finitely representable. `τ` is otherwise arbitrary: it is part of the
   fixed part and may be any function satisfying the localization condition.

3. **τ is not required to be polynomial-time computable.** The paper always assumes this.
   It is a complexity assumption, and the task asks that nothing about computational
   complexity be stated, so it is left out of `Param`.

4. **Safety.** `HardCQ` requires that every head variable occur in the body (`CQ.Safe`).
   The paper defines a relational query as mapping every database to a *finite* relation
   `Q(D)`. A head variable missing from the body would range over the infinite `Const`, so
   `Q(D)` would be infinite whenever it is nonempty. Safety is therefore implicit in the
   paper's definitions. Head variables may repeat, and the body may contain constants.

5. **Computing `Q(D)`.** `CQ.eval` enumerates the assignments of active-domain constants to
   the variable occurrences of the body, keeps those that are homomorphisms, and takes the
   head tuples. Lemma `CQ.mem_eval` proves that for safe CQs this set equals
   `{h(x⃗) ∣ h ∈ Hom(Q, D)}`. Assignments are total functions `ℕ → ℕ`; only their values on
   `vars(Q)` matter, so this gives the paper's `Q(D)`. The enumeration only makes `count`
   computable (the acceptance check requires this). It does not change the definition.

6. **Atoms as positions.** `atoms(Q, x)` is a set of positions in the body list. Without
   self-joins, positions and atoms correspond one to one. A localized `τ` is localized on
   an atom given by its position.

7. **Localization quantifies over databases over `S`.** This is as in the paper ("for all
   databases `D₁` and `D₂`"), where databases are over the fixed schema.

8. **Schema in the fixed part.** The paper fixes a schema `S` along with the aggregate
   query ("For a fixed schema S and aggregate query A"). `Param` therefore contains `S`
   (a finite set of pairs `(R, k)` with distinct names), and `Q` must be over `S`. The
   database may contain facts of relations of `S` that do not occur in `Q`. The case
   (`caseOf`) depends only on `(Q, α)`.

9. **Cases.** `Case` contains the CQs syntactically: two CQs that differ only by renaming
   are different cases. Each case is a pair `(Q, α)` with `Q` safe, without self-joins and
   not all-hierarchical, and `α ∈ {Min, Max, CDist}`. The value function `τ` is part of
   `Param` but not of the case, since the result asserts that *some* localized `τ` exists
   for each case.

10. **Aggregate functions.** On a bag `B`, `Min(B)` and `Max(B)` are the least and greatest
    elements of its support, and `CDist(B)` is the number of distinct elements. On the empty
    bag each is `0`, following the paper's assumption `α(∅) = 0`.

11. **Invalid inputs.** The paper requires `D = Dⁿ ∪ Dˣ` with `Dⁿ`, `Dˣ` disjoint databases
    over `S`, and `f ∈ Dⁿ`. `Instance` holds only data (two `Finset Fact`s and a `Fact`).
    On an input that violates any of these conditions, `count` is `0` (see
    `Instance.Valid`). Duplicate facts cannot occur because databases are `Finset`s.

12. **Size.** A fact `R(a₁,…,aₖ)` has size `1 + len(R) + Σ len(aᵢ)`, where `len(n)` is the
    length of the binary representation of `n` (`Nat.log 2 n + 1`, so `len(0) = 1`). The
    size of an instance is the sum of the sizes of the facts of `Dⁿ`, of `Dˣ`, and of `f`.

## Correction by the experimenters (2026-12-06)

Item 3 of the modeling choices above is superseded. The paper always assumes that τ is computable in polynomial
time (Section 2), and without this condition the statement “there is a localized τ such
that the computation is hard” could be proved with a τ that is itself hard to compute. The
condition can be stated with Mathlib's Turing machines, and `Param` now has the field
`tau_efficient`: a multi-stack Turing machine computes τ on the word of a tuple of constants
in polynomial time (`IsEfficientlyComputable`, with `tupleWord`, `outputItems`, and
`natOfBits`). The word of a tuple lists its entries, in binary, each followed by an end-of-item marker; the output is three
items in binary, a sign, a numerator, and a denominator. Stages 2 and 3 are run again.
