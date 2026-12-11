import Spec
import Proof.Hard
import Proof.UpMain

/-!
# Proposition 5.7 (first sentence) of ten Cate, Kolaitis, Lutz, *Query Repairs*

* `Up.sigma2`: membership in `Σᵖ₂`, through the paper's algorithm: guess the two cores (as
  subsets of the bodies, with homomorphisms from the canonical instances onto them) and the
  renaming, then check universally that the guessed cores have only surjective endomorphisms
  (`Proof/UpDefs.lean`, `Proof/UpSem.lean`, `Proof/UpMain.lean`).
* `Hard.dpHard`: DP-hardness, by a reduction from `Clique × co-Clique` that follows the paper's
  construction (marked halves, per-variable markers making one side a core, and the budget
  `n` equal to the number of markers), with the coNP-hard core test realised by the
  "`T ⊎ Kₖ` is a core iff `T` has no `k`-clique" gadget (`Proof/HardDefs.lean`,
  `Proof/HardBasic.lean`, `Proof/Hard.lean`).
-/

theorem main : MainStatement := ⟨Up.sigma2, Hard.dpHard⟩
