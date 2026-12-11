# Notes on `Problem.lean`

Formalized result: Theorem 5.1, item 2 of Standke & Kimelfeld, *Tractability Frontiers of
the Shapley Value for Aggregate Conjunctive Queries* (PODS 2025; full version arXiv:2509.13565).
Section numbers refer to the full version, unless stated otherwise.

## Correspondence between definitions and the paper

| Lean | Paper |
|---|---|
| `Term`, `Atom`, `CQ` (`head`, `body`) | CQ `Q(x⃗) ← R₁(z⃗₁), …, R_q(z⃗_q)` (Sec. 2, "Conjunctive queries"): `x⃗` is a sequence of variables, `z⃗_j` are sequences of variables and constants. `body` is `atoms(Q)`. |
| `CQ.vars`, `CQ.IsFree`, `CQ.atomsOf` | `vars(Q)`, `vars_F(Q)` (the variables of `x⃗`), `atoms(Q, x)` (Sec. 2) |
| `CQ.SelfJoinFree` | "a self-join is a repeated relation symbol in the body of Q" (Sec. 2) |
| `CQ.Safe` | implicit: a relational query maps `D` to a *finite* relation `Q(D)` (Sec. 2); see the modeling choices |
| `CQ.HierarchicalWrt`, `CQ.AllHierarchical`, `CQ.QHierarchical` | "Hierarchical CQs" paragraph (Sec. 2): hierarchical w.r.t. `V`; all-hierarchical; q-hierarchical = all-hierarchical and for all `x, y`, if `atoms(Q,y) ⊊ atoms(Q,x)` and `y` free then `x` free |
| `CQ.IsHom`, `CQ.headImage`, `CQ.answers` | `Hom(Q, D)` and `Q(D) := {h(x⃗) ∣ h ∈ Hom(Q, D)}` (Sec. 2) |
| `CQ.LocalizedOn`, `CQ.Localized` | "τ is localized on an atom R(z⃗) of Q(x⃗)" (Sec. 2, "Aggregate queries"); "localized τ" in Thm 5.1 = localized on some atom |
| `Agg`, `Agg.Valid`, `Agg.eval`, `ithSmallest` | `Avg` and `Qnt_q` with `q ∈ (0,1)_ℚ` (Thm 5.1; definitions in Sec. 2, with `α(∅) = 0`) |
| `Case` | the pairs `(Q, α)`: `Q` a CQ without self-joins that is not q-hierarchical (the "Otherwise" of Thm 5.1), `α ∈ {Avg} ∪ {Qnt_q ∣ q ∈ (0,1) ∩ ℚ}` |
| `Param` | the fixed part: `(Q, α)`, the schema `S` ("for a fixed schema S and aggregate query A", Sec. 2), and the localized value function `τ` |
| `caseOf` | projection of `(Q, α)` |
| `Instance` | the input: database `D = Dⁿ ∪ Dˣ` (endogenous / exogenous facts) and a fact `f` (Sec. 2, "Shapley value for AggCQs") |
| `size` | standard size of the database and fact, binary encoding of numbers |
| `aggQuery` | `A(D) = α({{τ(t⃗) ∣ t⃗ ∈ Q(D)}})` (Sec. 2) |
| `shapley` | Equation (1) with players `P = Dⁿ`, utility `ν(C) = A(C ∪ Dˣ) − A(Dˣ)` (Sec. 2) |
| `count` | the natural-number code `ratCode` of `Shapley(f, A)[D]` (or 0 on illegal inputs) |

## Encoding of the rational value as a natural number

`Shapley(f, A)[D]` is a rational number `r` (all values `τ(t⃗)` are rational, see below).
`count = ratCode r = Nat.pair (intCode n) d`, where `r = n/d` with `d > 0` and
`gcd(|n|, d) = 1` (Lean's `Rat.num`, `Rat.den`), `intCode z = 2z` for `z ≥ 0` and `2|z| − 1`
for `z < 0`, and `Nat.pair a b = b² + a` if `a < b`, else `a² + a + b`.

* From `r` to the code: reduce `r` to lowest terms, apply `intCode` and `Nat.pair`
  (arithmetic on numbers of polynomially many bits).
* From the code `N` back to `r`: `(a, d) = Nat.unpair N` (integer square root), then
  `n = a/2` if `a` is even and `n = −(a+1)/2` if `a` is odd, and `r = n/d`.
Both directions are computable in polynomial time, and the code is injective (`intCode` is
injective and `Nat.pair` is a bijection), so the number determines the value and vice versa.

## Modeling choices

1. **Constants.** The paper's infinite domain `Const` is taken to be `ℤ`. The paper's value
   functions interpret constants as numbers, and its hardness constructions (App. D.3) use
   negative integers, so integers are the natural choice; since `τ` is an arbitrary
   function, the choice of a concrete countably infinite domain loses no generality.
   Variables and relation names are natural numbers.
2. **Value function and its codomain.** The paper has `τ : Const^k → ℝ` (with `k = ar(Q)`)
   computable in polynomial time. Here `τ : (Fin k → ℤ) → ℚ`. Values are rational so that
   the Shapley value is a rational number (a polynomial-time computable function returns
   finitely represented numbers; the value functions used by the paper, `τ_id`, `τ_{>b}`,
   `τ_ReLU`, are rational-valued on integer constants). The paper's assumption that `τ` is
   computable in polynomial time is a complexity condition and is **not** formalized; `τ` is
   an arbitrary rational-valued function satisfying the localization condition.
3. **Localization.** `LocalizedOn` is the paper's definition verbatim: for all databases
   `D₁, D₂` and homomorphisms `h₁, h₂` into them with `h₁(z⃗) = h₂(z⃗)`,
   `τ(h₁(x⃗)) = τ(h₂(x⃗))`. Databases there range over all finite sets of facts (not only those
   over `S`); this is equivalent, since homomorphisms only use facts of the relations of `Q`,
   which belong to `S`. Assignments `h` are total functions on variable names (`ℕ → ℤ`);
   only their values on `vars(Q)` matter. "Localized τ" in the theorem is taken as
   "localized on some atom of `Q`" (`CQ.Localized`), which is a field of `Param`.
4. **CQ representation.** The body is a `Finset` of atoms (the paper's `atoms(Q)`), so the
   order of atoms is irrelevant and each self-join-free CQ has one representation, up to the
   names of variables (variable names are part of the syntax of the query). The head is a
   list of variables; repetitions are allowed, as the paper only says "a sequence of
   variables". The query is required to be **safe** (every head variable occurs in the body):
   the paper defines a relational query as mapping a database to a *finite* relation, which
   for a CQ over an infinite domain requires safety. Under safety, `Q(D)` is computed in
   `CQ.answers` by enumerating the assignments of `vars(Q)` to the active domain of `D`
   that are homomorphisms; this equals `{h(x⃗) ∣ h ∈ Hom(Q, D)}` since a homomorphism maps
   every body variable into the active domain.
5. **Schema.** The schema `S` is part of the fixed part (`Param.schema`), as a finite set of
   pairs (name, arity) with distinct names, which must contain every relation of `Q` with the
   arity of its atom. `S` may contain relations not used by `Q`; their endogenous facts are
   players of the game (as in the paper's definition). The schema is *not* part of `Case`:
   cases are exactly the pairs `(Q, α)`.
6. **Quantile.** `Qnt_q(B) = ½(x_{⌈q|B|⌉} + x_{⌊q|B|+1⌋})`, with `x_i` the `i`-th element of `B`
   (1-based) **in increasing order**. This follows the published version (paper.txt,
   Sec. 2: "the i-th element of B when the elements are sorted by increasing order") and the
   proofs of both versions ("the i-th smallest element"); the full version's Sec. 2 says
   "i-th largest", which is inconsistent with its own algorithm and hardness proof. For
   `q ∈ (0,1)` and `|B| ≥ 1`, both indices lie in `[1, |B|]`.
7. **Empty bag.** Following the paper's assumption `α(∅) = 0`: `Avg(∅) = Qnt_q(∅) = 0`.
8. **Aggregate parameter.** `Qnt_q` is in `Case` for every rational `q` with `0 < q < 1`;
   `Avg` has no parameter.
9. **Illegal inputs.** `count` is `0` when the instance violates the paper's input
   restrictions (`Valid`): some fact of `Dⁿ ∪ Dˣ` is not over `S` (unknown relation name or
   wrong arity), `Dⁿ` and `Dˣ` are not disjoint, or `f ∉ Dⁿ`. The fact `f` is given
   separately from the database; it is legal only if it is an endogenous fact.
10. **Instance and size.** The database is given by two finite sets of facts (`Finset`), a
    fact being a relation name and a list of integers. The size is the sum over the facts of
    `Dⁿ`, of `Dˣ`, and of `f` of `1 + bitLen(R) + Σᵢ (bitLen(|aᵢ|) + 1)`, where `bitLen n` is
    the length of the binary representation of `n` (1 for `0`) and the extra `1` per
    constant is its sign bit.
11. **Shapley value.** Equation (1) with `P = Dⁿ`:
    `Σ_{C ⊆ Dⁿ∖{f}} |C|!(|P|−|C|−1)!/|P|! · (ν(C ∪ {f}) − ν(C))`, `ν(C) = A(C ∪ Dˣ) − A(Dˣ)`.

## Correction by the experimenters (2026-12-06)

The last sentence of item 2 of the modeling choices is superseded. The paper always assumes
that τ is computable in polynomial time (Section 2), and without this condition the
statement “there is a localized τ such that the computation is hard” could be proved with a
τ that is itself hard to compute. The condition can be stated with Mathlib's Turing
machines, and `Param` now has the field `tau_efficient`: a multi-stack Turing machine
computes τ on the word of a tuple of constants in polynomial time
(`IsEfficientlyComputable`, with `tupleWord`, `outputItems`, and `natOfBits`). The word of
a tuple lists its entries, as a sign digit and the absolute value in binary, each followed
by an end-of-item marker; the output is three items in binary, a sign, a numerator, and a
denominator. Stages 2 and 3 are run again.
