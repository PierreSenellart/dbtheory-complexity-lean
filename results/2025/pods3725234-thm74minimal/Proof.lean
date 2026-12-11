import Proof.Final

/-!
# Theorem 7.4, k-Minimal Sufficient Reason part

For every odd `k ≥ 3`, `k-Minimal Sufficient Reason({0,1}, D_H)` restricted to well-formed
instances is NP-hard: 3-colorability reduces to it by an ordered first-order reduction
(`threeCol_red`), and 3-colorability is NP-hard in the library.

## Relation to the paper's proof

The paper (Section 9.4; Theorem 7 and Corollary 5 of the full version) reduces a Vertex
Cover variant to the question "is `X = ∅` *not* a sufficient reason?". With `X = ∅`, minimality
is automatic, so that reduction maps yes-instances to *no*-instances of k-MSR: it is a
many-one reduction to the complement (coNP-hardness, as the full version states), not
NP-hardness under many-one (here: first-order) reductions. The construction here keeps the
paper's ingredients (Hamming-distance gadgets in which a "violated constraint" yields negative
points strictly closer than a positive guard, with `(k+1)/2` positive points so that any
`(k+1)/2` such negatives defeat a positive classification) and adds two things:

* a *switch* coordinate `s` with `x̄[s] = 0` and `X = {s}`: every positive point has a
  negative *mirror* differing only at `s`, so every vector with `s = 0` is classified
  negatively. Hence `{s}` is always a sufficient reason, and it is minimal iff `∅` is not,
  i.e. iff some vector is classified positively, iff the graph is 3-colorable;
* the source problem is 3-colorability (dual-rail coordinates `(v, c, ±)` per vertex and
  color), whose constraints all have two or three literals, so that each bad pattern can be
  detected with a fixed gap; every bad pattern comes in `(k+1)/2` clones, each with a private
  coordinate that also makes the points pairwise distinct, as well-formedness requires.

Files: `Proof/Defs.lean` (tags, semantics, formulas), `Proof/Char.lean` (the interpreted
relations), `Proof/Core.lean` (pigeonhole on the `k`-NN witness set, distance differences),
`Proof/Main.lean` (well-formedness and the two directions), `Proof/Final.lean` (the
reduction).
-/

theorem main : MainStatement := fun q =>
  DescriptiveComplexity.NP.hard_of_orderedReduction (threeCol_red q)
    DescriptiveComplexity.threeCol_NP_hard
