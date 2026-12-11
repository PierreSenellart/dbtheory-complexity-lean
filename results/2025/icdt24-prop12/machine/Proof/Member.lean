import Proof.Size
import Proof.CheckPoly

/-!
# Membership in NP
-/

namespace Proof

open Problem Spec Turing.MultiTapeTM Cslib.Complexity

/-- The problem on token lists: the token-list views of the yes-instances. -/
def Q : Set X := {x | ∃ i, toX i = x ∧ IsYes i}

theorem Q_mem_NP : Q ∈ NP encX := by
  refine mem_NP_of_check (p := 64 * (Polynomial.X + 1) ^ 2) decW checkF_polyTime
    (fun x w h => sound x w h) ?_
  rintro _ ⟨i, rfl, h⟩
  obtain ⟨w, hw, hlen⟩ := witness_size i h
  refine ⟨w, hw, ?_⟩
  simpa using hlen

theorem reduce_to_Q : PolyTimeReducible enc encX {i | IsYes i} Q :=
  ⟨toX, ComputableInPolyTime.of_eq fun i => (enc_eq_encX i).symm, fun i =>
    ⟨fun h => ⟨i, rfl, h⟩, fun ⟨j, hj, h⟩ => toX_injective hj ▸ h⟩⟩

theorem isYes_mem_NP : {i | IsYes i} ∈ NP enc := reduce_to_Q.mem_NP Q_mem_NP

end Proof
