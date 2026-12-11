import Proof.HardSort
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute

/-!
# NL-hardness (Section 4.2)
-/

namespace WM.Hard
open Problem Turing Turing.MultiTapeTM Cslib.Complexity

theorem computable_G : ComputableInLogSpace G encSTCON encBits := by
  refine writer.computableInLogSpace_of_reachesOut 3 fun I => ?_
  obtain ⟨regs, hr, hb⟩ := writer_out I
  exact ⟨(181, regs), G I, [], by simpa using hr, rfl, by simp, by simpa using hb⟩

theorem computable_red : ComputableInLogSpace red encSTCON Spec.enc := by
  have h₁ : ComputableInLogSpace G encSTCON (encFramed encBits) :=
    (computableInLogSpace_frame encBits).comp computable_G
  have h₂ : ComputableInLogSpace (fun I => [false] ++ G I) encSTCON encBits :=
    ComputableInLogSpace.bitsAppend (ComputableInLogSpace.const _) computable_G
  refine ComputableInLogSpace.append h₁ h₂ fun I => ?_
  simp only [encFramed_apply, encBits_apply, G_eq]
  rfl

/-- **Hardness**: for every class of proof trees, `WhyMinimal` for the fixed query is NL-hard. -/
theorem logSpaceHard (c : Case) : LogSpaceHard NL Spec.enc {i | IsYes (param c) i} :=
  STCON.logSpaceHard.trans ⟨red, computable_red, fun I => (isYes_red_iff I c).symm⟩

end WM.Hard
