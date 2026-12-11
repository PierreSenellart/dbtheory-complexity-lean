import Spec
import Proof.Final
import Proof.HardPoly

/-!
# Theorem 5.4: deciding synchronous resets is PSPACE-complete

* Membership (`Memb.isYes_mem_PSPACE`): failing synchronous resets is the reachability of a joint
  configuration of two runs with equal resets from which two transitions with equal labels and
  different resets are enabled (`Memb.not_sync_iff_jreach`); region equivalence makes this a
  reachability question in a graph of polynomial-size nodes (`Memb.jreach_of_path`,
  `Memb.path_of_jreach`), decided by Savitch's midpoint game with a polynomial-time verifier.
* Hardness (`Hard.pspaceHard`): a prenex QBF is evaluated by a sweep machine whose registers are
  stored in clocks of a timed CEA; the CEA fails synchronous resets exactly when the formula is
  true and closed (`Hard.red_correct`), and the construction is polynomial-time (`Hard.p_red`).
-/

theorem main : MainStatement :=
  ⟨Memb.isYes_mem_PSPACE, Hard.pspaceHard⟩
