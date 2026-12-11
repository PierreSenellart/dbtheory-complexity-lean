import Spec
import Proof.Member
import Proof.HardSem

/-!
# Corollary 6.4: evaluation of PGQext is NL-complete (data complexity)

* Membership (`PGQ.mem_NL`): for a fixed well-formed query, an instance is turned in logarithmic
  space (by finite-state transducers, `PGQ.logspace_g`) into an ordered token structure, on which
  one FO(TC) sentence defines the answer (`PGQ.Iface.defQuery`, the translation of the paper's
  Theorem 6.1, over the interface `PGQ.tokIface`); FO(TC) model checking is in `NL`.
* Hardness (`PGQ.Hard.logSpaceHard`): directed reachability reduces in logarithmic space to the
  fixed query `(x) ->* (y)` over the extended view built from one binary relation.
-/

theorem main : MainStatement :=
  ⟨fun q => PGQ.mem_NL q, ⟨PGQ.Hard.paramH, PGQ.Hard.logSpaceHard⟩⟩
