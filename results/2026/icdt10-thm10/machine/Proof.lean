import Spec
import Proof.NP
import Proof.Hard

/-!
# Theorem 10: Schedulability is NP-complete

* membership in NP: `Proof.schedulability_mem_NP` (`Proof/NP.lean`);
* NP-hardness: `Proof.schedulability_npHard` (`Proof/Hard.lean`), by the paper's reduction
  (Proposition 12), taken from `ThreeColoring` (equivalent to 2-Orientability by the
  Gallai–Roy–Vitaver theorem) and with the bound corrected from `3|E| + 3` to `3|E| + 2`.
-/

theorem main : MainStatement :=
  ⟨Proof.schedulability_mem_NP, Proof.schedulability_npHard⟩
