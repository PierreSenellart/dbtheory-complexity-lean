# Notes on `Problem.lean`

Paper: C. Standke, B. Kimelfeld, *Tractability Frontiers of the Shapley Value for
Aggregate Conjunctive Queries* (full version, arXiv:2509.13565). Formalized result:
Theorem 3.3. For each fixed aggregate CQ `A = α ∘ τ ∘ Q` with `τ ≡ c`, `α` constant
per singleton, `α({{c}}) ≠ 0`, and `Q` self-join-free and not all-hierarchical, the
problem is: given a database `D = Dⁿ ∪ Dˣ` and a fact `f ∈ Dⁿ`, compute
`Shapley(f, A)[D]`.

## Definitions and what they formalize

| Lean | Paper (full version, Section 2 unless stated) |
|---|---|
| `Const`, `Var`, `Term` | The infinite domain `Const` of constants, the variables, and the terms of atoms ("variables and constants"). |
| `Atom`, `CQ` | A CQ `Q(x⃗) ← R₁(z⃗₁), …, R_q(z⃗_q)`: `x⃗` is a sequence of variables, and each `z⃗ⱼ` is a sequence of variables and constants. |
| `CQ.vars` | `vars(Q)`, the variables in `x⃗` or in some `z⃗ⱼ`. |
| `CQ.atomsOf` | `atoms(Q, x)`. |
| `CQ.HierarchicalWrt`, `CQ.AllHierarchical` | "Hierarchical w.r.t. `V`" and "all-hierarchical" (hierarchical w.r.t. `vars(Q)`). |
| `CQ.NoSelfJoins` | "No self-joins": no repeated relation symbol in the body. |
| `CQ.Safe` | Every head variable occurs in the body (see the modeling choices). |
| `Fact`, `Schema`, `Fact.OverSchema` | Facts `R(a₁,…,a_k)`; a schema is a finite set of relation schemas `R/k` with distinct names; a fact is over `S` if `R/k ∈ S`. |
| `evalTerm`, `IsHom`, `answers` | Homomorphisms `h : vars(Q) → Const` with `R(h(z⃗)) ∈ D` for every atom; `Q(D) = {h(x⃗) : h ∈ Hom(Q,D)}`. |
| `CQ.varList`, `adom`, `assignments`, `answersFin` | `Q(D)` as a computable finite set: the same images `h(x⃗)`, with `h` ranging over the assignments of the variables of `Q` to the active domain of `D`. The theorem `coe_answersFin` proves that, for a safe `Q`, `answersFin Q D` equals `answers Q D` (the paper's semantics). `mem_assignments` is an auxiliary lemma for that proof. |
| `valueBag`, `aggEval` | The bag `{{τ(t⃗) : t⃗ ∈ Q(D)}}` and `A(D) = α({{τ(t⃗) : t⃗ ∈ Q(D)}})`. |
| `ConstantPerSingleton` | Section 3.1: `α` is constant per singleton if `α(B) = α(B′)` for every `a` and all nonempty bags `B`, `B′` over `{a}`. A nonempty bag over `{a}` is `replicate m a` with `m > 0`. |
| `shapley` | Equation (1): `Shapley(p, ν) = Σ_{C ⊆ P∖{p}} |C|!(|P|−|C|−1)!/|P|! · (ν(C∪{p}) − ν(C))`. |
| `shapleyAgg` | `Shapley(f, A)[D]`: the players are `Dⁿ`, and `ν(C) = A(C ∪ Dˣ) − A(Dˣ)`. |
| `Param` | The fixed part: a schema `S` and an AggCQ `A = α ∘ τ ∘ Q` over `S`, with the hypotheses of Theorem 3.3 (listed below). |
| `Param.τ` | The value function `τ ≡ c`. |
| `Instance` | The input: the database `D`, given as its endogenous part `Dⁿ` (`endo`) and exogenous part `Dˣ` (`exo`), and the fact `f` (`fact`). |
| `bitLength`, `factSize`, `size` | Size of the input (see below). |
| `Valid` | The input conditions of the paper: the facts are over the schema, `Dⁿ ∩ Dˣ = ∅`, and `f ∈ Dⁿ`. |
| `shapleyValue` | `Shapley(f, A)[D]` for the instance. |
| `count` | The natural number `|Dⁿ|! · Shapley(f, A)[D] / α({{c}})` on valid instances, and `0` otherwise. |

### Fields of `Param`

* `schema`, `schema_nodup`: the fixed schema `S`, with distinct relation names.
* `Q`, `Q_over_schema`: the CQ. Each atom uses a relation of `S` with the matching arity.
* `Q_safe`: every head variable occurs in the body.
* `Q_noSelfJoins`: `Q` has no self-joins (hypothesis of Theorem 3.3).
* `Q_not_allHierarchical`: `Q` is not all-hierarchical (hypothesis of Theorem 3.3).
* `c`: the constant of `τ ≡ c` (hypothesis of Theorem 3.3).
* `α`, `α_empty`: the aggregate function `B_fin(values) → values`, with the paper's
  standing assumption `α(∅) = 0`.
* `α_constPerSingleton`: `α` is constant per singleton (hypothesis of Theorem 3.3).
* `α_c_ne_zero`: `α({{c}}) ≠ 0` (hypothesis of Theorem 3.3).

## The natural number `count` and its relation to the value

For a valid instance, let `n = |Dⁿ|` (the number of distinct facts in `endo`) and
`a = α({{c}})`, a fixed nonzero rational that belongs to the parameter. Then

    Shapley(f, A)[D] = a · count / n!        and        count = n! · Shapley(f, A)[D] / a.

`count` is defined as `⌊n! · Shapley(f, A)[D] / a⌋₊`. For valid instances the quantity
inside the floor is always a natural number, so the floor does not change it. This
follows from the definitions:

* `A(D′) = α(replicate |Q(D′)| c)`. This is `0` if `Q(D′) = ∅`, and `a` otherwise,
  because `α` is constant per singleton.
* A CQ is monotone, so every marginal `ν(C ∪ {f}) − ν(C)` is `0` or `a`.

Therefore `n! · Shapley / a = Σ_{C} |C|!(n−|C|−1)! · [marginal ≠ 0]`, which is in `ℕ`.
This is the paper's Proposition 3.2.

Both directions of the transformation run in polynomial time:

* from `count` to the value: compute `n` (count distinct facts), compute `n!`
  (`O(n log n)` bits), multiply by the fixed rational `a`, and divide;
* from the value to `count`: multiply by `n!` and divide by `a`.

## Modeling choices

1. **Numbers are rationals.** The paper writes `τ : Const^k → ℝ` and
   `α : B_fin(ℝ) → ℝ`. Here `c : ℚ` and `α : Multiset ℚ → ℚ`. Reasons:
   * the paper assumes that `τ` is computable in polynomial time, so `c` must be a
     finitely representable number;
   * the output of an FP^#P function is a finite string;
   * the task description states that the value is rational;
   * every aggregate function named in Theorem 3.3 (Min, Max, CDist, Avg, `Qnt_q`)
     maps bags of rationals to rationals.

   Only the values of `α` on bags of copies of `c` (and on `∅`) affect the problem.
2. **`τ` is stored as its constant.** `Param` holds `c` instead of a function `τ`, and
   `Param.τ` is the function constantly equal to `c`. This is exactly the hypothesis
   `τ ≡ c`. A constant function is localized on every atom and is computable in
   polynomial time, so the paper's other standing assumptions on `τ` hold.
3. **The schema is part of the fixed part.** The paper defines the problem "for a
   fixed schema S and aggregate query A". Relation names and constants are natural
   numbers. The schema is a list of `(name, arity)` pairs with distinct names.
   Relations of the schema that do not occur in `Q` are allowed. Their facts are
   players of the game.
4. **The CQ must be safe** (`Q_safe`: every head variable occurs in the body). The
   paper defines a relational query as mapping every database to a *finite* relation
   `Q(D)`, and the bag `{{τ(t⃗) : t⃗ ∈ Q(D)}}` must be finite for `α` to apply. Without
   safety, a head-only variable would make `Q(D)` infinite whenever it is nonempty.
5. **"Not all-hierarchical" is a field of `Param`.** The task describes the fixed part
   as restricted "as in the statement", and Theorem 3.3 is about exactly these
   queries. So every hypothesis on `A` in the theorem is a field of `Param`: `τ ≡ c`,
   `α` constant per singleton, `α({{c}}) ≠ 0`, no self-joins, and not all-hierarchical.
6. **Representation of CQs.** Atoms are identified by their position in the body.
   This is harmless because there are no self-joins, so atoms are pairwise distinct.
   The head is a list of variables, possibly with repetitions, as allowed by "`x⃗` is
   a sequence of variables". Homomorphisms are total maps `Var → Const`. Their values
   outside `vars(Q)` do not matter, so `Q(D)` is the paper's set.
7. **Evaluation is computable.** `count` evaluates `Q(D)` through `answersFin`, which
   enumerates the assignments of the variables of `Q` to the active domain of `D`.
   `coe_answersFin` proves that this equals the declarative definition `answers`
   (`Q(D) = {h(x⃗) : h ∈ Hom(Q, D)}`) for every safe CQ. All parameters are safe.
8. **Instances.** `Dⁿ` and `Dˣ` are lists of facts, read as the sets of their
   elements, since a database is a set of facts. `f` is a fact. The paper requires:
   * every fact is over the schema (relation name in `S` with the right arity);
   * `Dⁿ` and `Dˣ` are disjoint;
   * `f ∈ Dⁿ`.

   On an instance that violates any of these (`¬ Valid p I`), `count` is `0`. Valid
   instances can also have `count = 0` (for example, when `f` never changes the
   result).
9. **Size.** Every number (relation name or constant) is written in binary with
   `bitLength n = max(1, ⌊log₂ n⌋ + 1)` bits. A fact `R(a₁,…,a_k)` has size
   `bitLength R + Σ bitLength aᵢ + k + 1`: one separator per position, plus one per
   fact. The size of an instance is the sum of the sizes of all listed facts (in
   `endo` and `exo`, with repetitions) and of `f`. The parameter (schema, query, `c`,
   `α`) is fixed and not measured.
10. **The game.** Equation (1) is implemented literally, with weights
    `|C|!(|P|−|C|−1)!/|P|!` and `C` ranging over the subsets of `P ∖ {f}`. Here `P` is
    the finite set of endogenous facts and `ν(C) = A(C ∪ Dˣ) − A(Dˣ)`, so `ν(∅) = 0`.
