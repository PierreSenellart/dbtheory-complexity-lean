import Spec
import Proof.Machine

/-!
# Proposition 4.15: `SVC^pdr_{q_{R¬ST}}` is `#P`-hard

Every function in `#P` reduces parsimoniously to `#SAT` (Valiant, in the library), and `#SAT` is
computable in polynomial time with an oracle for the bits of `Problem.count`
(`Reduction.sharpSAT_oracle`). The latter follows the proof of the paper: the reduction of
Livshits et al. (Proposition 4.6 of their paper), carried out on the database `D_S̄` where `S` is
replaced by its complement, so that the positive-drastic wealth function of `q_{R¬ST}` coincides
with the drastic one of `q_{RST}` with exogenous `S`-facts:

* `#SAT` is encoded as a digit of the number of independent sets of a bipartite graph
  (`Reduction.sharpSAT_eq_digit`);
* the number of independent sets is recovered by interpolation from the Shapley values of a
  fact `α` adjacent to `j` pendant vertices, `j = 0, …, m + 1`
  (`Reduction.count_div_db`, `Reduction.diff_eq`, `Reduction.ratSolve_sysOf_eq`).
-/

open Cslib.Complexity

theorem main : MainStatement := by
  intro α enc f hf
  obtain ⟨r, hr, hfr⟩ := CookLevin.SharpSAT_sharpPHard enc f hf
  have h := Reduction.sharpSAT_oracle.preprocess hr
  have hf' : f = fun a => SharpSAT (r a) := funext hfr
  rw [hf']
  exact h
