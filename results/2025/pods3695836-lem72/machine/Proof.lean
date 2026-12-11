import Spec
import Proof.DB
import Proof.Graph
import Proof.Enc
import Proof.Writer
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness

/-!
# Proof of Lemma 7.2

Following Appendix J of the paper: a reduction from 2DM (bipartite perfect matching), here
composed with the classical reduction from directed reachability (`STCON`, which the library
proves `NL`-complete) to 2DM. Given an instance `I` of `STCON` on `n` vertices, the bipartite
graph `Ev I` (`Proof.Graph`) has a matching with `n - 1` edges exactly when `t` is reachable from
`s`. The database `db_M` of the paper (`Proof.DB`) for this graph, with the target multiset
`{{s, (n - 1)#t}}`, is a yes-instance exactly when such a matching exists. The instance is written
by a counter program in logarithmic space (`Proof.Enc`, `Proof.Writer`).
-/

open Cslib.Complexity Lem72

theorem main : MainStatement := by
  intro q
  obtain ⟨sv, tv, hchain⟩ := q.descendingChain
  have hsv : ((sv.num : ℚ≥0) / (sv.den : ℚ≥0)) = sv := NNRat.num_div_den sv
  have htv : ((tv.num : ℚ≥0) / (tv.den : ℚ≥0)) = tv := NNRat.num_div_den tv
  have hred : LogSpaceReducible encSTCON Spec.enc STCON {i | Problem.IsYes q i} := by
    refine ⟨red sv.num sv.den tv.num tv.den, computableInLogSpace_red _ _ _ _, fun I => ?_⟩
    simp only [Set.mem_ofPred_eq, Problem.IsYes, red_db, red_targetMultiset, hsv, htv]
    rw [← matching_iff]
    rw [glbCqaEq_iff vc_injective vc_ne_zero q hchain (I.n - 1)
      (fun M hM hmat => card_le_of_isMatching hM hmat)]
    exact ⟨fun h => ⟨red_wellFormed _ _ _ _ I sv.den_ne_zero tv.den_ne_zero, h⟩, fun h => h.2⟩
  exact fun _ enc A hA => (STCON.logSpaceComplete.2 enc A hA).trans hred
