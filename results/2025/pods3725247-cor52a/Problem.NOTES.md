# Notes on `Problem.lean`

Paper: Kolaitis, Pardal, Virtema, Wijsen, *Rewriting Consistent Answers on Annotated Data*,
PODS 2025. Result: Corollary 5.2, first item: for a closed self-join-free conjunctive query
`q` with a set `Σ` of key constraints (one for each relation of `q`) whose attack graph
contains a (weak or strong) cycle, and for every `ε ≥ 1`, the problem APPROX(q, Σ, ε) is
L-hard under first-order reductions.

The published statement and the full version agree on Section 5 (APPROX, Proposition 5.1,
Corollary 5.2), so there is no difference to record.

## The decision problem

APPROX(q, Σ, ε) (Section 5, p. 110:16) is a function problem with several admissible
outputs: on an `N`-database `𝔇`, return `q(𝔇')` for some repair `𝔇'` of `𝔇` with
`q(𝔇')/opt ≤ ε`, `opt = mCA_N(q, Σ, 𝔇) + 1`. As asked in the task, the problem is
not the graph of this relation. Instead, the fixed part contains, with `q`, `Σ`, and `ε`, a
function `solver` that returns an admissible output on every input database. The decision
problem for this value of the fixed part asks whether `solver` returns `0` on the input
database. This follows Proposition 5.1, whose claim is phrased as "APPROX(q, Σ, ε) returns
0". There is one decision problem for each `(q, Σ, ε, solver)`, so a statement that holds
for each of them holds for every way of solving APPROX(q, Σ, ε).

## Declarations and the paper's definitions they formalize

- `Atom`, `Atom.vars`, `Atom.arity`: a relational atom `R(ȳ; z̄)` in the paper's notation
  (Section 3: key attributes occupy the leftmost positions; Section 4.4: `R(ȳ; z̄)`).
- `Query`: a closed conjunctive query (Section 2, "Conjunctive Queries") together with its
  set `Σ` of key constraints. The paper writes the key constraints into the atoms
  ("key constraints that can be read from the query", Section 4). A query is a list of atoms,
  and every variable is existentially quantified, so the query is closed by construction.
  The order of the list is the order of the conjuncts and has no effect on anything defined.
- `Query.SelfJoinFree`: sjfCQ (Section 2): no relation symbol occurs twice. Because each
  atom carries its own key, this gives exactly one key constraint per relation of `q`.
- `Query.PositiveArities`: a schema's relation symbols have positive arity (Section 2).
- `Query.InKeyClosure`: `(var(ȳ))⁺_{Σ(q\R)}` (Section 4.4), with
  `Σ(q) = {key(R) → var(R) | R ∈ q}`. It is defined as the least set containing `var(ȳ)`
  and closed under the dependencies of the atoms other than `R`. This is the syntactic
  closure (Armstrong's axioms, as the paper says), and it equals the union of the
  `Y_n` sets written out in the proof of Lemma 4.14.
- `Query.Cooccur`, `Query.Attacks`: Definition 4.10 (attack), written with a non-empty
  sequence `x₁ :: rest` of variables.
- `Query.AttackEdge`, `Query.AttackGraphHasCycle`: Definition 4.11 (attack graph). "Contains
  a (weak or strong) cycle" means "contains a directed cycle". Every cycle of the attack
  graph is either weak or strong (Koutris–Wijsen [26]), so we do not need to define weak
  and strong attacks. Edges join different atoms, so every cycle has length at least 2.
- `NDatabase`: an `N`-database for the bag semiring `N = (ℕ, +, ·, 0, 1)` (Section 2,
  "K-relations and K-databases"). The countable set `A` of data values is `ℕ`, and relation
  symbols are natural numbers. A relation is a function from tuples, given as `List ℕ`, to
  `ℕ`.
- `NDatabase.Sub`: `𝔇' ⊆ 𝔇` (Section 2 / Section 3).
- `NDatabase.SatKeys`: `𝔇 ⊨_N Σ`, i.e. `Supp(𝔇)` satisfies the key constraints
  (Definition 3.2, Definition 3.3(1)).
- `NDatabase.IsRepair`: Definition 3.3 (repair). The `𝔇''` in the maximality condition
  ranges over all `N`-databases.
- `NDatabase.adom`: the active domain (Section 2).
- `Query.eval`: the semiring semantics `q(𝔇)` of a closed CQ (Section 2, following [19]): a
  sum over the assignments of active-domain values to the quantified variables of products
  of annotations. An assignment is a function `ℕ → ℕ` that takes active-domain values on
  the variables of `q` and is `0` elsewhere. This matches assignments `var(q) → D` one to
  one. The sum is a `finsum`. It is only applied to repairs of a finite database, whose
  active domain is finite, so the sum has finitely many non-zero terms.
- `Query.mCA`: Definition 3.5, `mCA_N(q, Σ, 𝔇) = min_{𝔇' ∈ Rep(𝔇, Σ)} q(𝔇')`, written as
  `sInf` of the set of values on repairs. This set is non-empty for the databases
  considered.
- `Query.ApproxOutput`: the admissible outputs of APPROX(q, Σ, ε) (Section 5). It uses the
  paper's ratio form `q(𝔇')/opt ≤ ε` over `ℝ`, with `opt = mCA_N(q, Σ, 𝔇) + 1`.
- `Fact`, `Instance`, `Instance.toDB`: the input `N`-database written as the list of its
  annotated facts `R(t) ↦ n`.
- `Instance.WellFormed`: when an input list is a legal `N`-database for APPROX(q, Σ, ε).
- `size`, `Fact.size`, `binLen`: the input size.
- `Param`: the fixed part `(q, Σ, ε)` restricted as in Corollary 5.2, first item, together
  with the solver.
- `IsYes`: the decision problem described above.

## Modeling choices

1. **Representation of `Σ`.** Each atom carries its key: the number of key positions is
   the length of `Atom.key`, and the key positions are the leftmost ones (the paper's
   convention). Empty keys and empty non-key parts are allowed; the paper does not exclude
   them. Variables are natural numbers. An atom may repeat a variable. Atoms contain no
   constants: the paper's CQs have only variables.
2. **Schema.** The input database is over the schema of `q`: its relation symbols are
   those of `q`, with the arities they have in `q`. The paper says "an arbitrary
   `N`-database" without naming the schema. Relations outside `q` would have no key
   constraint and no effect on `q`.
3. **Restrictions on the input (in `IsYes`, not in `Instance`).** `Instance` is a plain list
   of facts with no proof fields. If a list is not well formed, it is a no-instance:
   `IsYes` requires `Instance.WellFormed`. Well formed means:
   - every fact uses a relation symbol of `q` with its arity;
   - no pair (relation symbol, tuple) is listed twice, so the list encodes a function;
   - some fact has a non-zero annotation. The paper only considers `K`-databases with a
     non-empty active domain (Section 2).

   Listed facts may have annotation `0`. They are then outside the support, exactly as an
   unlisted fact.
4. **The solver.** `Param.solver : Instance → ℕ` is any function, with no computability
   requirement. On every well-formed instance it must return an admissible output of
   APPROX(q, Σ, ε) (`Param.solver_admissible`). Its values on ill-formed instances are not
   constrained, and they do not matter because those instances are no-instances. Such a
   solver always exists: the minimum of `q` over the repairs is admissible because `ε ≥ 1`.
5. **`ε`.** `ε` is a real number with `ε ≥ 1`. The paper's example uses `ε = 1.5`. It is
   part of the fixed part, so the instance contains no real number.
6. **Size.** Each number is counted by the length of its binary representation (`binLen n =
   max (Nat.size n) 1`, so `0` counts 1): relation symbols, data values, and annotations
   alike. The paper does not give annotations in unary. Each fact also counts 1 more for
   delimiters. The size of the list is the sum of the sizes of its facts.
7. **Attack graph vertices.** The vertices are the positions of the atoms in the list. For a
   self-join-free query, this is the same as the paper's atoms. All variables of a closed
   query are bound, so "bound in `q`" in Definitions 4.10–4.11 holds automatically.
