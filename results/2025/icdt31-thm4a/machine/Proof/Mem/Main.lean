import Proof.Mem.Space

namespace Proof.Mem
open Problem Cslib.Complexity

theorem membership : ∀ q : Param, {i | IsYes q i} ∈ PSPACE Spec.enc := by
  rintro ⟨q, hq⟩
  exact ⟨decider q, ps_decider q, fun I => (decider_iff q hq I).symm⟩

end Proof.Mem
