import Spec
import Proof.Poly
import Proof.Correct

/-!
# Theorem 5.11: #ADORNMENTS is #P-hard

The paper reduces from #PP2CNF, whose #P-hardness (Provan and Ball) is not available in the
library and is only known under Turing reductions, which `SharpPMetricHard` does not allow.
We follow the idea of the paper's proof (one IDB predicate per clause, whose adornments
record the ways of satisfying it, and a query predicate joining all clauses, whose adornments
are the satisfying assignments), but reduce from #SAT, which the library proves #P-hard under
parsimonious reductions (`Cslib.Complexity.CookLevin.SharpSAT_sharpPHard`). Truth values are
carried by constants in the heads of adornments, so the reduction is parsimonious:
`count (reduce φ) = SharpSAT φ` (`Reduction.count_reduce`).
-/

open Cslib.Complexity

theorem main : MainStatement := by
  have hred : ParsimoniousReducible encCNF Spec.enc SharpSAT Problem.count :=
    ⟨Reduction.reduce, Reduction.Raw.reduce_poly, fun φ => (Reduction.count_reduce φ).symm⟩
  exact (CookLevin.SharpSAT_sharpPHard.trans hred).sharpPMetricHard
