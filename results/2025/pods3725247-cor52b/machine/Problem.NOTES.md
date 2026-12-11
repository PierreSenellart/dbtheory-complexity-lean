# Notes on `Problem.lean`

Paper: Kolaitis, Pardal, Virtema, Wijsen, *Rewriting Consistent Answers on Annotated Data*,
PODS 2025 (Proc. ACM Manag. Data 3(2), Article 110). Result: Corollary 5.2, second item:
if the attack graph of a closed self-join-free CQ `q` (with a set `Σ` of key constraints,
one per relation of `q`) contains a strong cycle, then for every `ε ≥ 1`, APPROX(q, Σ, ε)
is NP-hard under first-order reductions.

The statement, the definition of APPROX(q, Σ, ε), and the proof of Proposition 5.1 are
the same in the published paper and in the full version. The definitions below follow the
published text.

## The decision problem chosen

APPROX(q, Σ, ε) (Section 5) is a function problem: on input an N-database `𝔇`, output the
value `q(𝔇′)` of `q` on some repair `𝔇′` of `𝔇` with `q(𝔇′)/opt ≤ ε`, where
`opt = mCA_N(q, Σ, 𝔇) + 1`. Several outputs may be admissible. The decision problems are
built so that they cover every way of solving APPROX(q, Σ, ε). The fixed part contains,
along with `q`, `Σ`, `ε`, a function `solve` that returns an admissible output on every
(valid) N-database. The question is whether `solve` returns `0` on the input database. There is one decision problem for each value of `Param`, so each choice of
`solve` gives its own problem. The graph of the relation (is `v` an admissible output?) is
deliberately not used.

## Declarations

### Syntax: queries, keys, attack graph

- `Atom`, `Query`: a conjunctive query `∃y⃗ (R₁(z⃗₁) ∧ … ∧ Rₖ(z⃗ₖ))` (Section 2,
  "Conjunctive Queries"). The arguments of atoms are variables only, as in the paper
  ("each `z⃗ᵢ` is a tuple of variables"). There are no constants. Variables and relation
  symbols are natural numbers. *Closed*: every variable of the query is existentially
  quantified, so a query is given just by its list of atoms. All variables are bound.
- `Query.vars`: `var(q)`, with no repeats.
- `Query.SelfJoinFree`: "no relation symbol occurs more than once in `q`".
- `KeySpec`, `KeysValid`: the set `Σ` of key constraints, one for each relation of `q`.
  By the paper's convention (Section 3), the key attributes are the leftmost positions, so
  a key constraint on `R` is given by its number `k` of key positions. *Modeling choice:*
  `1 ≤ k ≤ arity(R)`, following the signature `[n, k]` with `1 ≤ k ≤ n` of Koutris–Wijsen
  [26]. The paper relies on [26] for the attack-graph notions and does not discuss an empty
  key. The arity of `R` is the length of the unique atom of `q` with symbol `R`.
- `keyVars`, `nonKeyVars`: `key(R) = var(y⃗)` and `var(z⃗)` for an atom `R(y⃗; z⃗)`.
- `atomFD`, `fdsWithout`, `fdsAll`: the FD `key(R) → var(R)` induced by an atom, `Σ(q \ R)`,
  and `Σ(q)` (Section 4.4). Atoms are identified by their position in the list, which is
  unambiguous because `q` is self-join-free.
- `InClosure Λ X x`: `x ∈ X⁺_Λ`, i.e. `Λ ⊨ X → x`. The paper defines this through
  semantic entailment and notes that Armstrong's axioms derive it. We use the standard
  inductive attribute closure (start from `X`, and add `rhs` whenever `lhs` is in the
  closure). This closure is sound and complete for FD entailment.
- `Attacks`: Definition 4.10. The non-empty sequence `x₁,…,xₙ` is the list `x₁ :: rest`.
  "Occur together in some atom of `q`" is stated for each pair of consecutive positions.
- `AttackEdge`: Definition 4.11, an edge from an atom to a *different* atom when the first
  attacks a key variable of the second.
- `StrongAttack`, `HasStrongCycle`: the paper refers to [26] for weak and strong cycles.
  Following Koutris–Wijsen: an attack `F ⇝ G` is *weak* if `K(q) ⊨ key(F) → key(G)`, where
  `K(q) = {key(H) → var(H) | H ∈ q}` (= `fdsAll`), and *strong* otherwise. A cycle is strong
  if it contains at least one strong attack. *Formulation:* "the attack graph contains a
  strong cycle" is stated as "there is a strong attack `F ⇝ G` with `F` reachable from `G`".
  This is the same as having a closed walk that contains a strong attack, and the same as
  having a simple directed cycle that contains it, because a closed walk through an edge
  contains a simple cycle through that edge.

### Databases, repairs, consistent answers

- `Instance`: an N-database (bag database, semiring `N = (ℕ, +, ·, 0, 1)`) given as a list
  of annotated facts `(R, t, n)`, meaning `R^𝔇(t) = n`. Tuples that are not listed have
  annotation `0`. The instance holds data only.
- `BagDB`, `Instance.toDB`: a K-database as a family of K-relations `R : 𝔸ⁿ → K` (Section 2),
  with data values in `ℕ` (the countable set `𝔸`). Sub-databases and repairs range over
  all such families of functions, as in Definition 3.3.
- `Valid`: the input restrictions, placed in `IsYes` as the task asks (an input that
  violates them is a no-instance):
  * the schema is the set of relation symbols of `q` with their arities from `q`. Section 4
    says "we consider only sjfCQs and key constraints that can be read from the query", and
    `Σ` has one key for each relation of `q`. A fact over another symbol, or one with the
    wrong arity, makes the input invalid;
  * the list is functional: no pair (relation, tuple) is listed twice, so it determines a
    K-relation. Zero annotations are allowed and mean the same as an absent tuple;
  * the active domain is non-empty. Section 2 says "we only consider K-databases with a
    non-empty active domain", i.e., some `R(t) ≠ 0`.
- `SubDB`: `𝔇′ ⊆ 𝔇` (Section 2 / Section 3): `Supp(R^{𝔇′}) ⊆ Supp(R^𝔇)`, with equal
  values on `Supp(R^{𝔇′})`.
- `SatisfiesKeys`: `𝔇′ ⊨_K Σ`, i.e. `Supp(𝔇′)` satisfies the FO key sentence
  `∀x⃗ y⃗ z⃗ (¬R(x⃗,y⃗) ∨ ¬R(x⃗,z⃗) ∨ y⃗ = z⃗)` for every relation of `q`, over tuples of the
  arity of `R`.
- `IsRepair`: Definition 3.3 (`𝔇′ ⊂ 𝔇″` means `𝔇′ ⊆ 𝔇″` and `𝔇′ ≠ 𝔇″`).
- `activeDomain`: the active domain of a sub-database `𝔇′` of the instance, i.e. the values
  that occur in a tuple of `Supp(𝔇′)`. It is computed from the fact list of the instance,
  which is exactly the active domain of `𝔇′` whenever `𝔇′ ⊆ 𝔇`. That condition holds for
  every repair, and repairs are the only databases on which it is used.
- `assign`, `evalQuery`, `valueOn`: the semiring semantics of a CQ (Section 2):
  `q(𝔇) = ∑_{a⃗ ∈ D^{|y⃗|}} R₁^𝔇(β(z⃗₁)) × … × Rₖ^𝔇(β(z⃗ₖ))`, with `β = (a⃗/y⃗)` and `D` the
  active domain of `𝔇` (of the repair `𝔇′` when evaluating `q(𝔇′)`). `y⃗` is the list of
  all variables of `q` (closed query), and tuples `a⃗` are functions from positions of `y⃗`
  to `D`.
- `mCA`: Definition 3.5 over N, `mCA_N(q, Σ, 𝔇) = min_{𝔇′ ∈ Rep(𝔇,Σ)} q(𝔇′)`, written as
  the infimum in `ℕ` of the set of values on repairs. That set is non-empty and finite, so
  this is the minimum.
- `Admissible`: the admissible outputs of APPROX(q, Σ, ε) on `𝔇`, namely `q(𝔇′)` for some
  repair `𝔇′` with `q(𝔇′)/opt ≤ ε`, where `opt = mCA_N(q, Σ, 𝔇) + 1`. The division is in
  `ℝ`.

### The four required declarations

- `Param`: the fixed part, as restricted for Corollary 5.2 (second item). It contains:
  * `q` (closed, self-join-free);
  * `keys` (`Σ`, one key per relation of `q`);
  * `ε : ℝ` with `1 ≤ ε`. *Modeling choice:* `ε` is a real constant. The paper writes
    "for every ε ≥ 1" and gives `ε = 1.5` as an example;
  * the hypothesis that the attack graph of `q` contains a strong cycle;
  * `solve : Instance → ℕ` with `solve_admissible`: on every valid instance (see `Valid`),
    `solve` returns an admissible output of APPROX(q, Σ, ε). This is how "every way of
    solving APPROX(q, Σ, ε)" enters the fixed part. On invalid inputs `solve` is
    unconstrained, and those inputs are no-instances anyway.
- `Instance`: the measured part, an N-database (see above).
- `size`: the sum over the listed facts `(R, t, n)` of `1 + |R| + Σ_{v∈t} |v| + |n|`, where
  `|m| = max 1 (Nat.size m)` is the length of the binary representation of `m`. The paper
  does not give annotations in unary, so they are counted in binary like every other number.
- `IsYes P 𝔇`: `𝔇` is valid (see `Valid`) and `P.solve 𝔇 = 0`.
