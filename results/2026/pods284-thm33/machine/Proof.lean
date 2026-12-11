import Spec
import Proof.Final

/-!
# Proof of Theorem 3.3 (Standke–Kimelfeld), as stated by `MainStatement`

Every `#P` function is computed in polynomial time with the bits of `Problem.count q` as an
oracle. The reduction (see `Proof/`):

* `Proof.Count`: Proposition 3.2 — `count` is the weighted number of sets on which `f` is pivotal.
* `Proof.Embed`, `Proof.Game`: a non-all-hierarchical CQ contains atoms `R ∋ x ∌ y`,
  `T ∋ y ∌ x`, `S ∋ x, y`; databases encoding a bipartite graph, with `M` "killer" facts, have
  pivotal sets in bijection with the independent pairs of the graph.
* `Proof.SatGraph`: the bipartite graph of a CNF formula, whose dominating sets of `v` literals
  are its satisfying assignments.
* `Proof.Comb`, `Proof.Formula`: inverting the counts for `M = 0, …, Lp` recovers `#SAT`.
* `Proof.Oracle`, `Proof.PolyPost`, `Proof.PolyInst`, `Proof.Final`: polynomial-time oracle
  program, via the parsimonious `#P`-hardness of `#SAT` (Cook–Levin).
-/

theorem main : MainStatement := Proof.main'
