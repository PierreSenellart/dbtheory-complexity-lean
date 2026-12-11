# REPORT: `MainStatement` (Lemma 7.3) cannot be proved

## Verdict

**What blocks the proof:** the paper's proof has a gap that cannot be repaired in general. As a
consequence, **the paper's result itself is false for some aggregate operators, unless P = NP**.
The formalization states the paper's result faithfully, so `MainStatement` is unprovable for the
same reason: proving it would prove P = NP.

* **The gap.** The reduction from SIMPLE MAX CUT writes the number `m_e`, with `e = 2|E|`, into
  the database (`T(v, v, m_e)`). Definition 7.1 only says that *some* `m_i ∈ ℚ≥0` exists for
  each `i`. Nothing makes `i ↦ m_i` computable in polynomial time, or even makes `m_i` short.
  The proof assumes this without saying so. The assumption holds for AVG (`m_i = i + 2`) and for
  PRODUCT (`m_i = 2^{i+1}`), but it fails for some aggregate operators.
* **A counterexample operator.** Below is an aggregate operator `F` that is legitimate under the
  paper's definition (Section 5.1: any function of finite multisets of `ℚ≥0` that is `ℚ≥0`-valued
  on non-empty multisets). It has a bounded descending chain. Two things follow:
  1. Every admissible `m_i` for `F`, for *any* of its descending chains, is at least `2^(2^i)`,
     so it takes at least `2^i` bits to write. The paper's reduction therefore has exponential
     output size and is not a polynomial-time reduction. **Checked in Lean.**
  2. For `F`, the decision problem `{I | Problem.IsYes q I}` is in P. Then `NPHard` for it
     implies P = NP (library: `PolyTimeReducible.mem_P`). **Pen-and-paper sketch, not checked in
     Lean**; the argument is given below.

  So `MainStatement` implies P = NP. It is false if P ≠ NP, and it cannot be proved without
  proving P = NP.

`Proof.lean` is unchanged (`main` is still `sorry`), and `scripts/check.sh` prints
`CHECK FAILED: sorry is used`.

## The operator (checked in Lean: `report/Counterexample.lean`)

Let `g(i) = 2^(2^i)` and let `z(X)` be the number of occurrences of `0` in `X`:

```
F(X) = 2                  if some q ∈ X has q ≥ g(z(X))      ("X is big")
F(X) = 1 / (1 + z(X))     otherwise
```

To check the file, run `lake env lean report/Counterexample.lean` from the project root. It
compiles with no errors, and its theorems depend only on `propext`, `Classical.choice` and
`Quot.sound`. It proves:

* `agg : Problem.AggregateOperator`: `F` is non-negative.
* `hasBDC : Problem.HasBoundedDescendingChain F`, with `s = 1`, `t = 0`, `m_i = g(i)`. In detail:
  `F({{1, k#0}}) = 1/(1+k)` is strictly decreasing, and `F({{j#g(i), 1, k#0}}) = 2 > 1/(1+k')`
  whenever `j > 0` and `k' ≤ k ≤ i`.
* `param : Problem.Param`: an instance of the fixed part with this operator.
* `chain_t_eq_zero`: every descending chain `(s, t)` of `F` has `t = 0`.
* `bound_forces_huge`: for every descending chain `(s, t)` of `F` and every `i`, every `m` that
  satisfies the boundedness condition of Definition 7.1 at index `i` has `g(i) ≤ m`. The
  instance `j = 1`, `k' = k = i` of the condition is enough.

The paper's construction needs an admissible `m_{2|E|}`, so for this `F` it must write a
rational `≥ 2^(2^(2|E|))`, which has at least `2^(2|E|)` bits. Replacing `g` by an
uncomputable fast-growing function (for example Busy Beaver) gives an operator for which the
construction is not even computable.

## Why the problem for `F` is in P (sketch, not checked in Lean)

Let the input `I` have size `n`. Decoding `Spec.enc` is routine. The sign conditions of
`IsYes` are checked directly. The rest goes as follows. In a repair, a *block* is the set of
db-facts that share a key, and every repair takes exactly one fact from every block.

1. **Computing `τ = F(X)`.** Count `z = z(X)`. Then test whether some `q ∈ X` satisfies
   `q ≥ 2^(2^z)`, that is `num(q) ≥ den(q) · 2^(2^z)`. The test is immediate (false) when
   `2^z` exceeds the bit length of `num(q)`. Otherwise it is a polynomial computation.
2. **Certainty** (output not `⊥`). Every repair has an embedding iff some `a, b` satisfy three
   conditions: the `S₁`-block of `a` is exactly `{S₁(a, c₁)}`, the `S₂`-block of `b` is
   exactly `{S₂(b, c₂)}`, and some `T(a, b, ·)` is a fact. If no such pair exists, take the
   repair that picks a non-`c₁` fact in every `S₁`-block that has one, and likewise for `S₂`.
   It has no embedding. (This matches the acyclic attack graph of the query.) If the input is
   not certain, it is a no-instance.
3. **If `τ = 2`.** Every repair `r` has `F(r) ≤ 2`, so a certain input is a yes-instance.
4. **If `τ = 1/(1+z)`.** For a repair `r`, write `Z(r)` for its number of 0-valued embeddings,
   and say `r` is big if some embedding value is `≥ g(Z(r))`. Then `F(r) ≤ τ` iff `r` is not
   big and `Z(r) ≥ z`. So we must decide whether some repair is not big and has `Z(r) ≥ z`.
   * Let `C` be the set of `T(a, b, 0)` with `S₁(a, c₁)` and `S₂(b, c₂)` in db. Let `r*` be
     the repair that picks `c₁`, `c₂` and the `0`-fact wherever possible. Then
     `max_r Z(r) = Z(r*) = |C| =: M`. If `M < z`, the answer is no.
   * Every value in db is `< 2^n`. Let `L` be least with `g(L) > max value`; then
     `2^L ≤ 4n`. If `M ≥ L`, then `r*` is not big and `Z(r*) = M ≥ z`, so the answer is yes.
   * If `M < L`, enumerate the subsets `W ⊆ C`. There are `≤ 2^L ≤ 4n` of them. For each `W`
     with `|W| ≥ z`:
     * Let `A` be the keys `a` whose `S₁`-block is `{S₁(a, c₁)}`, together with the
       `x`-values of `W`. Define `B` in the same way for `S₂`.
     * Build the repair `r_W`. It picks `S₁(a, c₁)` exactly for `a ∈ A` and a non-`c₁` fact
       elsewhere, and does the same for `S₂`. For each `T`-key in `A × B` it picks the
       `0`-fact if there is one, and otherwise the fact with the least value.
     * Test whether `r_W` is not big and `Z(r_W) ≥ z`.

     *Correctness.* Let `r` be a witness and let `W` be its set of 0-valued embeddings. The
     embeddings of `r_W` are at keys in `A × B`, and `r` has embeddings at all those keys too.
     So `Z(r_W) ≥ |W| = Z(r) ≥ z`. Every non-zero value of `r_W` is at most the value of `r` at
     the same key, which is `< g(Z(r)) ≤ g(Z(r_W))`. So `r_W` is not big. The converse is
     immediate, because `r_W` is a repair.

All the steps are polynomial, so `{I | IsYes param I} ∈ P` for `Spec.enc`. If `MainStatement`
held, `PolyTimeReducible.mem_P` would put every NP problem in P.

## Relation to the formalization

The formal statement quantifies over every `Problem.Param`. That means every aggregate operator
with a bounded descending chain, exactly as in the paper's Lemma 7.3, and `param` above is one
of them. The obstruction is therefore not a formalization artefact.

The paper's proof would go through with an extra hypothesis that is outside what I may change:
some admissible sequence `i ↦ m_i` (with `s`, `t`) is computable in time polynomial in `i`. For
example, `Param` could carry such a function together with a `ComputableInPolyTime` certificate.
With that hypothesis, the reduction from the library's `SimpleMaxCut_npComplete` that the paper
describes is the natural route. The correctness argument of the paper (both directions, including
the `j = 0` exchange step) is sound; only the polynomial-time computability of the map `G ↦ db_G`
fails in general.

## What was tried

* I read Appendix K of the full version and the definitions in `Problem.lean` and `Spec.lean`.
* I checked that the combinatorial part of the paper's argument is correct. The `⇒` direction
  even simplifies: it does not need `r'` to be a repair. It suffices that
  `F({{s, k'#t}}) < F({{j#m_e, s, k#t}})`, where `k'` counts the cut edges from `V₁` to
  `V₂ \ V₁`.
* I found the computability gap and built the Lean-checked operator above, which shows the gap
  cannot be closed for all operators.
