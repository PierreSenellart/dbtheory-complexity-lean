import Spec
import Proof.UpMain
import Proof.Hardness

/-!
# Theorem 5.15(3) (with the closing sentence) for ⪯^edit-dist-specialization-verification

* `Up.mem_SigmaP_three`: membership in `Σᵖ₃` (the paper's upper bound argument: guess the cores
  and a renaming, then universally check that no fitting competitor contained in `q` is closer,
  where competitors are bounded via Proposition 5.15).
* `Hard.hardness`: `Πᵖ₂`-hardness, by a reduction from `∀∃`-QBF to the complement of size-bounded
  fitting existence with the empty Boolean query, with a candidate that always fits and whose
  core is just above the size bound (following the structure of the paper's proof of
  Theorem 5.17(4), with a self-contained hardness argument for the fitting problem).
-/

theorem main : MainStatement := ⟨Up.mem_SigmaP_three, Hard.hardness⟩
