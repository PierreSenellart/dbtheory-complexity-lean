import Spec
import Proof.PolyTime
import Proof.Correct

/-!
# Proof of Theorem 6.2

We reduce CNF satisfiability (NP-hard by Cook–Levin, `Cslib.Complexity.CookLevin.SAT_npHard`)
to non-zeroness of FNNs in `K(1, 1)`, following the strategy of the paper (Appendix A.7):
an input `x ∈ ℝ` is turned into `n` values in `[0, 1]` that encode an assignment, and the
formula is simulated on these values; the output is non-zero iff every clause has a literal
whose value is on the "true" side of `1/2`.

The construction (`FNNRed.build`, applied after renaming variables to `0, …, n-1`) differs from
the paper's in two details, both simplifications:
* bits are produced by iterating the tent map `s ↦ ReLU(2s - 2·ReLU(2s - 1))` instead of the
  exact bit-extraction network `N^split`; every itinerary is realised by some input
  (`FNNRed.start`), which suffices since only the side of `1/2` matters;
* the paper's Claim 2 (unsatisfiable ⇒ the simulated value is `≤ 1/2`) is replaced by
  rounding each value at `1/2`, which yields an assignment that some clause falsifies.
Literal values are `ReLU(±(2y - 1))`, clauses are their sums, and the conjunction is computed
by a chain of `min`s, `min(a, b) = a - ReLU(a - b)`, starting from the constant `1`.
-/

theorem main : MainStatement :=
  Cslib.Complexity.CookLevin.SAT_npHard.trans
    ⟨FNNRed.reduction, FNNRed.reduction_polyTime, FNNRed.reduction_correct⟩
