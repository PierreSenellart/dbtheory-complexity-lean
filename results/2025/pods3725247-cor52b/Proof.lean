import Spec
import Proof.WellFormed

/-!
# Corollary 5.2, second item

For every fixed part (a closed self-join-free conjunctive query `q` whose attack graph
contains a strong cycle, its key constraints, `ε ≥ 1`, and a solver of APPROX(q, Σ, ε)),
the problem is NP-hard: SAT reduces to it by a relativized first-order reduction
(`Proof.reduction`).

The proof follows the paper: Proposition 5.1 (annotating the facts with a number larger
than `ε` turns a falsifying repair into the only admissible output `0`,
`Proof.solve_eq_zero_iff`) composed with the coNP-hardness of CERTAINTY(q) for queries
with a strong cycle (Koutris–Wijsen), which is formalized here: a strong cycle yields a
strong cycle of length two (`Proof.exists_strong_two_cycle`), and the reduction from SAT
through the query `{R₀(x; y), S₀(y, z; x)}` (`Proof.falsifying_of_sat`,
`Proof.sat_of_falsifying`).
-/

theorem main : MainStatement := fun P =>
  DescriptiveComplexity.NP.hard_of_relOrderedReduction (Proof.reduction P)
    DescriptiveComplexity.sat_NP_hard
