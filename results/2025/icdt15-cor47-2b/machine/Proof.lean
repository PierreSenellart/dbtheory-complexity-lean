import Spec
import Proof.Hard

/-!
# Proof of Corollary 4.7(2), second sentence

* Membership (`Proof.isYes_mem_DP`): by Theorem 4.4, `q'` is a ⪯^cod-generalization for `(q, E)`
  iff it is a most-specific fitting CQ for `(E⁺ ∪ {e_q}, E⁻)`; that is (`Proof.main_char`), iff
  the input is well formed with at most `b` examples, `q'` is a candidate, `q'` maps to `e_q` and
  to every positive example (NP), the product `e_q × Π E⁺` maps to `q'` (NP; the product has
  polynomial size for a bounded number of examples), and `q'` maps to no negative example (coNP).
* Hardness (`Proof.isYes_dpHard`): reduction from pairs of a 3-colorable graph and a
  non-3-colorable graph, with one negative example (`b = 1`).
-/

theorem main : MainStatement :=
  ⟨Proof.isYes_mem_DP, ⟨1, Proof.isYes_dpHard⟩⟩
