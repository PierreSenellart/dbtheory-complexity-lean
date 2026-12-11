# Notes on `Problem.lean`

Source: Standke and Kimelfeld, "Tractability Frontiers of the Shapley Value for Aggregate
Conjunctive Queries", Theorem 6.1, item 2. Section numbers refer to the full version
(`paper/full-version.txt`).

The family of problems: for a fixed schema `S`, a fixed CQ `Q` without self-joins that is
not sq-hierarchical, and a fixed value function `τ` that is localized on an atom of `Q`,
the input is a database `D = Dⁿ ∪ Dˣ` and a fact `f ∈ Dⁿ`. The output is
`Shapley(f, Dup ∘ τ ∘ Q)[D]`, encoded as a natural number (see "The number `count`" below).

## Declarations and the paper definitions they formalize

| Lean | Paper |
|---|---|
| `Term`, `Atom`, `CQ` | Conjunctive query `Q(x̄) ← R₁(z̄₁), …, R_q(z̄_q)`. The head `x̄` is a sequence of variables, and each `z̄ⱼ` is a sequence of variables and constants (Sec. 2, "Conjunctive queries"). |
| `Fact` | Fact `R(a₁, …, aₖ)` (Sec. 2, "Relational databases"). |
| `Term.eval`, `Atom.inst` | `h(z̄)`: every variable `y` is replaced by `h(y)`, and constants are left unchanged. |
| `CQ.arity` | `ar(Q)`, the length of the head. |
| `CQ.bodyVars`, `CQ.vars` | `vars(Q)`: the variables in `x̄` or in some `z̄ⱼ`. |
| `CQ.atomsOf` | `atoms(Q, x)`. |
| `CQ.NoSelfJoins` | No relation symbol is repeated in the body. |
| `CQ.IsAllHierarchical` | All-hierarchical: hierarchical with respect to `vars(Q)` (Sec. 2, "Hierarchical CQs"). |
| `CQ.IsSqHierarchical` | sq-hierarchical: all-hierarchical, and `atoms(Q,x) ⊊ atoms(Q,y)` implies that `x` is existential (Sec. 6). |
| `CQ.IsHom` | Homomorphism `h ∈ Hom(Q, D)`. |
| `CQ.headTuple`, `CQ.answers` | `Q(D) := {h(x̄) ∣ h ∈ Hom(Q, D)}`. |
| `CQ.IsLocalizedOn`, `CQ.IsLocalized` | `τ` localized on an atom `R(z̄)`: for all `D₁, D₂`, `h₁ ∈ Hom(Q,D₁)`, `h₂ ∈ Hom(Q,D₂)`, if `h₁(z̄) = h₂(z̄)` then `τ(h₁(x̄)) = τ(h₂(x̄))`. "Localized" means localized on some atom of `Q` (Sec. 2, "Aggregate queries"). |
| `Case` | One case per CQ `Q` without self-joins that is not sq-hierarchical (the "otherwise" of Theorem 6.1). |
| `Param` | The fixed part: the schema `S`, the case `Q` (a CQ over `S`), and a localized value function `τ`. The aggregate function is always `Dup`. |
| `caseOf` | The query of the fixed part. |
| `Instance` | The measured part of the input: `Dⁿ` (endogenous facts), `Dˣ` (exogenous facts), and the fact `f` (Sec. 2, "Shapley value for AggCQs"). |
| `size` | The total binary size of all facts. |
| `adom`, `CQ.extend`, `CQ.answersFin` | A computable version of `Q(D)`. Lemma `CQ.answersFin_eq` proves that it equals `CQ.answers` (the paper's `Q(D)`). |
| `dup` | `Dup(B) = 1` if some element of the bag `B` has multiplicity ≥ 2, and `0` otherwise (Sec. 2). |
| `aggValue` | `A(D) = Dup({{τ(t) ∣ t ∈ Q(D)}})` for `A = Dup ∘ τ ∘ Q`. The bag is `Multiset.map τ` applied to the set `Q(D)`, matching the paper's `{{f(x) ∣ x ∈ X}}` notation. |
| `utility` | `ν(C) := A(C ∪ Dˣ) − A(Dˣ)`. |
| `shapley` | Equation (1): `Shapley(f, ν) = Σ_{C ⊆ P∖{f}} |C|!(|P|−|C|−1)!/|P|! · (ν(C ∪ {f}) − ν(C))`, with players `P = Dⁿ`. |
| `Valid` | The conditions the paper places on the input (see below). |
| `count` | `Shapley(f, A)[D] · |Dⁿ|!` on valid inputs, and `0` otherwise. |
| `dup_mono`, `aggValue_mono`, `count_eq` | Auxiliary lemmas about the definitions. `count_eq` proves that, on a valid input, `(count : ℚ) = shapley · |Dⁿ|!` exactly. |

## The number `count` and the transformation to and from the Shapley value

On a valid input with `n = |Dⁿ|`:

- `count = Shapley(f, A)[D] · n!`.
- Conversely, `Shapley(f, A)[D] = count / n!`.

Both directions are computable in polynomial time from the instance: `n!` has `O(n log n)`
bits, and the transformation is one multiplication or division by `n!`.

Lemma `count_eq` proves that `count` is exactly `Shapley · n!`, not just its floor:

- The product is an integer, because `n!` cancels the denominators `n!` of Equation (1).
- It is non-negative, because `A` is monotone (`aggValue_mono`): the CQ is monotone, and a duplicate in the bag persists when answers are added.

So the `⌊·⌋.toNat` in the definition of `count` loses nothing.

## Modeling choices

1. **Constants.** The paper leaves `Const` as an abstract infinite domain. The specific value functions in the paper (`τ_id`, `τ_>b`, `τ_ReLU`) read constants as numbers, and the constructions in the appendix use integers (e.g. `−1`, `−2`). The Lean file takes `Const = ℤ`. Any other countable domain can be encoded into `ℤ`, and `τ` is arbitrary, so it can interpret the encoding.
2. **Codomain of `τ`.** The paper writes `τ : Const^k → ℝ`, and it always assumes that `τ` is computable in polynomial time. An algorithm can only output finitely represented numbers, so the Lean file takes rational values: `τ : (Fin ar(Q) → ℤ) → ℚ`. `Dup` depends only on which values of `τ` are equal. So every real-valued `τ` gives the same aggregate query as some rational-valued `τ` with the same equality pattern (`Const^k` is countable). Rational values also keep `count` computable, which `scripts/check.sh` requires.
3. **Polynomial-time computability of `τ`** (a standing assumption in the paper) is not encoded in `Param`, since the task says to state nothing about computational complexity. The only restriction on `τ` is that it is localized.
4. **Relation names and the schema.** Relation names are natural numbers. The schema `S` is a list of arities: name `i` has arity `S[i]`. The schema is part of the fixed part, as in the paper ("for a fixed schema S and aggregate query A"). It may contain relations that do not occur in `Q`. Their endogenous facts are players: they never change `A`, but they count in `|Dⁿ|`. `Param.overSchema` requires every atom of `Q` to use a relation of `S` with the right arity.
5. **Variables** are natural numbers. Queries that differ only by variable names, or by the order of the atoms, are different values of `Case`. The head may repeat a variable, since the paper only says that `x̄` is a sequence of variables. The head contains only variables.
6. **Safety.** `Case` requires every head variable to occur in the body (`CQ.Safe`). The paper does not state this condition, but it requires `Q(D)` to be a finite relation, which holds exactly when this condition holds. Under this condition, `vars(Q)` equals the set of body variables.
7. **Atoms.** `atoms(Q, x)` is represented by the positions in the body of the atoms where `x` occurs. Without self-joins, distinct positions are distinct atoms.
8. **Localized on an atom.** The definition quantifies over all finite sets of facts `D₁, D₂`, not only over databases over `S`. These are equivalent: if `h ∈ Hom(Q, D)`, then `h` is also a homomorphism into `{R(h(z̄)) ∣ R(z̄) ∈ atoms(Q)}`, which is a database over `S`.
9. **Answer tuples** are functions `Fin ar(Q) → ℤ`. Homomorphisms are total functions `ℕ → ℤ`; only their values on `vars(Q)` matter.
10. **Input encoding.** `Dⁿ` and `Dˣ` are finite sets of facts, and `f` is a fact. The paper restricts the input as follows. When the input violates any of these conditions, `count` is `0` (predicate `Valid`):
    - every fact of `Dⁿ` and `Dˣ` is over `S` (its relation is in `S`, with the right number of constants);
    - `Dⁿ ∩ Dˣ = ∅`;
    - `f ∈ Dⁿ`.
11. **Size.** An integer `z` has size `⌈log₂(|z|+1)⌉ + 1` (binary length of `|z|` plus a sign bit). A fact has size `(binary length of its relation name + 1) + Σ (sizes of its constants)`. The size of an instance is the sum of the sizes of the facts of `Dⁿ` and `Dˣ`, plus the size of `f`.
12. **`Dup`** is defined literally: `1` if some value has multiplicity at least 2 in the bag, `0` otherwise. The values `0`/`1` are used as rationals in `ν` and in Equation (1).
13. **Boolean queries.** The description of the result includes every non-sq-hierarchical CQ without self-joins, so Boolean queries (empty head) that are not hierarchical are kept as cases. For such a query, `Q(D)` has at most one tuple. So `A` is constantly `0`, and `count` is `0` on every instance.

## Correction by the experimenters (2026-12-06)

Item 3 of the modeling choices above is superseded. The paper always assumes that τ is computable in polynomial
time (Section 2), and without this condition the statement “there is a localized τ such
that the computation is hard” could be proved with a τ that is itself hard to compute. The
condition can be stated with Mathlib's Turing machines, and `Param` now has the field
`efficient`: a multi-stack Turing machine computes τ on the word of a tuple of constants
in polynomial time (`IsEfficientlyComputable`, with `tupleWord`, `outputItems`, and
`natOfBits`). The word of a tuple lists its entries, as a sign digit and the absolute value in binary, each followed by an end-of-item marker; the output is three
items in binary, a sign, a numerator, and a denominator. Stages 2 and 3 are run again.
