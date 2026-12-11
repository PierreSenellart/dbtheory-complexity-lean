import Spec
import Proof.Main

/-!
# Proof of Corollary 3

Following Section 3 of the paper: EU3SAT (3-CNF with three distinct variables per clause, NP-hard
by `Cslib.Complexity.EUThreeSAT_npHard`) reduces in polynomial time to MCS Assessment with
threshold `z = v ≤ n` (`MCSRed.reducible`). See `Proof/Defs.lean` for the construction,
`Proof/Combi.lean` for Lemmas 1–3, `Proof/Compute.lean` for the polynomial-time certificate and
`Proof/Main.lean` for correctness.
-/

theorem main : MainStatement :=
  Cslib.Complexity.EUThreeSAT_npHard.trans MCSRed.reducible
