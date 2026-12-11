# Notes on the proof of `MainStatement`

## Route taken, and how it differs from the paper

The paper (Appendix C) proves Theorem 14 like this: perfect code on 3-regular graphs reduces to
PartitionedRewriting (erasing case), which then reduces to testing transformations of the form
`a(Z₁ … Z_k) ⇝ a(Z_{π(1)} … Z_{π(k)})`. That proof could not be followed. The library has no
NP-hardness result for perfect code (or for PartitionedRewriting), and proving perfect code
NP-hard from scratch, together with the long combinatorial argument for the erasing case, is
far beyond what this proof needed.

Instead, `main` reduces from `Cslib.Complexity.PositiveOneInExactThreeSAT`, which the library
proves NP-hard (`PositiveOneInExactThreeSAT_npHard`). Each clause of the formula has three
positive literals. For a formula with clauses `c₀, …, c_{m-1}`, the reduction
(`Thm14.reduce`, `Proof/Construction.lean`) builds:

* body `σ = a( a(Z_{2j+2}, x_{u}, x_{v}, x_{w}, Z_{2j+3}) for each clause c_j = u ∨ v ∨ w )`;
* source `t = 0( 0(0,0,1,0,0) repeated m times )`;
* head `σ⋆ = a` and target `t⋆ = 0` (single nodes).

Each interval variable occurs exactly once in `σ` and never in `σ⋆`, so the instance meets
the restriction of Theorem 14. Node variables, however, are reused across clauses. The theorem
allows this, since its restriction applies only to interval variables. A match of a clause
pattern against `0(0,0,1,0,0)` puts `x_u, x_v, x_w` on three consecutive children, so exactly
one of them is `1` (`Thm14.window`). This turns matches into exact-one assignments and back
(`Thm14.oneSat_iff`). Because `t⋆` has no children, the "non-root" case of `Transforms` is
impossible, and the head always matches.

Formulas with the wrong syntax are mapped to a fixed no-instance (`Thm14.bad`).

**Consequence.** This proves `MainStatement` exactly as stated. It does not prove the stronger
fact that the paper's reduction also shows: hardness when no node variables are used and the
only variables are interval variables, each used once.

## Polynomial time

`Spec.enc (reduce φ)` is rewritten as an explicit bit-list program (`Thm14.reduceCode`,
equality `Thm14.encode_reduce`), certified with the library's `fun_prop` list and number
rules. It outputs a framed `List Bool` list, which `bits_encList_polyTime` converts to the
raw word. Interval-variable names `2j+2`, `2j+3` are written from the unary clause index `j`
given by `zipIdx`, using `(2j+2).bits = false :: (j+1).bits` and
`(2j+3).bits = true :: (j+1).bits`.

## Files

* `Proof/Construction.lean`: the reduction, its encoding as a bit program, polynomial time.
* `Proof/Match.lean`: inversion lemmas for `MatchTree` / `MatchForest` / `InContext`.
* `Proof/Correct.lean`: clause gadget, `Transforms` for the constructed instance, exact-one
  satisfiability.
* `Proof/Main.lean`: well-formedness, the interval-variable count, correctness, and the theorem.
