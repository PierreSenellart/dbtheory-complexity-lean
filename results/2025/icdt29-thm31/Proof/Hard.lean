import Proof.HardCorrect

/-!
# EXPTIME-hardness
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

/-- **The reduction from alternating machines.** -/
noncomputable def atmReduction : ATMAcceptSpace ≤ʳᶠᵒ[≤] (wellFormed ⊓ problem) :=
  layReduction ATMAcceptSpace progT.lay progT_wf (fun A _ _ _ _ => hInst A)
    (fun A _ _ _ _ => (ProgT.ser progT (x0 A 8)).symm)
    (fun A _ _ _ _ => hard_correct)

/-- **Hardness**: the problem is EXPTIME-hard. -/
theorem hard_EXPTIME : EXPTIME.Hard (wellFormed ⊓ problem) :=
  EXPTIME.hard_of_relOrderedReduction atmReduction atmAcceptSpace_EXPTIME_complete.2

end FCD
