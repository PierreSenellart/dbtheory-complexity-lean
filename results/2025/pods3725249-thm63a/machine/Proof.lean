import Spec
import Proof.PolyTime
import Proof.QueryAcyclic
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant

/-!
# Theorem 6.3 (first sentence) of Bienvenu, Figueira, Lafourcade (PODS 2025)

`eval-#ms_ACQ` is #P-hard under polynomial-time 1-Turing reductions, even for constant-free
queries. We reduce from #PerfMatch, the 0/1 permanent, which the library proves #P-hard under
metric (one-query) reductions (Valiant's theorem, `zeroOnePermanent_sharpPMetricComplete`).
The query map `Proof.reduce` builds `(q_G, D_G)` (see `Proof/Defs.lean`), whose number of minimal
supports is `n + perm(A)` (`Proof.count_reduce`); the recovery map `Proof.post` subtracts `n`.
-/

open Cslib.Complexity

theorem main : MainStatement := by
  refine zeroOnePermanent_sharpPMetricComplete.2.trans
    ⟨Proof.reduce, Proof.post, Proof.computableInPolyTime_reduce,
      Proof.computableInPolyTime_post, fun A => ?_⟩
  rcases Nat.eq_zero_or_pos A.length with h | h
  · rw [List.length_eq_zero_iff] at h
    subst h
    simp [Proof.post, ZeroOnePermanent, Matrix.permanent]
  · simp [Proof.count_reduce h, Proof.post, Nat.pos_iff_ne_zero.1 h]
