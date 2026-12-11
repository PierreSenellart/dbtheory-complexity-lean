import Spec
import Proof.Hard
import Proof.Mem

/-!
# Proposition 5.7 (first sentence) of ten Cate, Kolaitis and Lutz, *Query Repairs*

* `Σ₂ᵖ` membership: `EDMem.mem_sigma2`, a `Σ₂` second-order definition (guess the cores,
  the renaming, the homomorphisms onto the cores and an injection of the symmetric difference
  into the bound; check that every candidate endomorphism of the cores is surjective).
* DP-hardness: `EDHard.dp_hard`, an ordered first-order reduction from SAT-UNSAT.
-/

theorem main : MainStatement := ⟨EDMem.mem_sigma2, EDHard.dp_hard⟩
