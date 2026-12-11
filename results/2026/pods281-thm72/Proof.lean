import Spec
import Proof.Reduction

/-!
# Theorem 7.2: `CQNext[Σ, V]` is NP-hard for `V_elem`, `V^w_elem` and `V_{Q,D}`

Following the paper (Appendix E.2), by reduction from Hamilton circuits. The paper reduces from
directed Hamiltonian *path* with the path query `Q(x₁, …, xₙ) ← E(x₁, x₂), …, E(xₙ₋₁, xₙ)`; the
library provides directed Hamilton *circuit* (`DescriptiveComplexity.DirHamCircuit`), so the
query is closed into a circuit through the least vertex without leaving the acyclic queries:

    Q(x₁, …, xₙ) ← S(x₁), E(x₁, x₂), …, E(xₙ₋₁, xₙ), E(xₙ, y), S(y), V(x₁), …, V(xₙ)

over the database `{E(u, v) | uv arc} ∪ {S(min)} ∪ {V(v) | v vertex}`, with `S = ∅`. An answer
is a closed walk of length `n` through the least vertex; it is a Hamilton circuit iff its `n`
vertices are distinct, that is, iff
* `δ_{V_elem}({t}) ≥ n` (as in the paper);
* `δ_{V^w_elem}({t}) ≥ Σ_v w(v)`, with the weight `w(k) = k` and vertex values `2^i`;
* `δ_{V_{Q,D}}({t}) ≥ 2n + 1` (the `V`-facts count the distinct vertices, as the paper's
  `2n − 1` does for paths).

The reduction is a first-order interpretation (`Proof.interp`) writing the word of
`Spec.ser`-like shape directly; `Proof.correct'` checks it against `Spec.problem`.
-/

open DescriptiveComplexity

theorem main : MainStatement := fun c =>
  ⟨Proof.param c, Proof.caseOf_param c,
    NP.hard_of_relOrderedReduction (Proof.reduction c) dirHamCircuit_NP_hard⟩
