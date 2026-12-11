import Spec
import Proof.AvgMain

/-!
# Lemma 5.4 of Standke & Kimelfeld

For each of the two fixed aggregate queries, every function in `#P` is computable in polynomial
time with an oracle for the bits of `Problem.count`. Both reductions start from the 0/1
permanent (Valiant's theorem, `Cslib.Complexity.zeroOnePermanent_sharpPMetricComplete`):

* `Qnt_q ∘ τ_{>0} ∘ Q_xyy` (`Proof.qnt_main`): one query; the marginal contribution of the
  distinguished fact is `1/2` exactly on the perfect matchings (`Proof.delta_qnt`).
* `Avg ∘ τ_ReLU ∘ Q_xyy` (`Proof.avg_main`): polynomially many queries with `s` padding answers;
  the Shapley values form a Hilbert-type linear system (`Proof.shapley_avg`), uniquely solvable
  (`Proof.hilbert_unique`), solved exactly by the library's `ratSolve`.
-/

theorem main : MainStatement := by
  intro p
  cases p with
  | avg => exact Proof.avg_main
  | qnt q => exact Proof.qnt_main q
