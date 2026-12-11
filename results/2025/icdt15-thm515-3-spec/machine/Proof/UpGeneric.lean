import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.BoundedConjunction
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Tactic.PolyTime

/-!
# Bounded quantification over decoded objects in the polynomial hierarchy
-/

namespace Up

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

variable {α β : Type} {enc : α ↪ List Bool} {encW : β ↪ List Bool}

theorem mem_SigmaP_exists_decoded {k : ℕ} (hk : 1 ≤ k) (D : Decoder encW) {N : α → ℕ}
    (hN : ComputableInPolyTime N enc encUnary) {B : Set (α × β)}
    (hB : B ∈ SigmaP k (encPair enc encW)) :
    {a | ∃ b, (encW b).length ≤ N a ∧ (a, b) ∈ B} ∈ SigmaP k enc := by
  let dec : α × List Bool → α × β := fun x => (x.1, D.decode (unframe x.2))
  have hdec : ComputableInPolyTime dec (encPair enc encBits) (encPair enc encW) := by
    have := D.computableInPolyTime
    unfold dec
    polytime
  let C : Set (α × List Bool) :=
    {x | frame (encW (dec x).2) ++ dropFrame x.2 = x.2 ∧ (encW (dec x).2).length ≤ N x.1} ∩
      dec ⁻¹' B
  have hP : {x : α × List Bool | frame (encW (dec x).2) ++ dropFrame x.2 = x.2 ∧
      (encW (dec x).2).length ≤ N x.1} ∈ P (encPair enc encBits) := by
    refine ⟨fun x => decide (frame (encW (dec x).2) ++ dropFrame x.2 = x.2) &&
      decide ((encW (dec x).2).length ≤ N x.1), ?_, fun x => by simp⟩
    have := D.computableInPolyTime
    unfold dec
    polytime
  have hC : C ∈ SigmaP k (encPair enc encBits) :=
    inter_mem_SigmaP (SigmaP_mono (Nat.zero_le k) (P_subset_SigmaP_zero hP))
      ((show PolyTimeReducible (encPair enc encBits) (encPair enc encW) (dec ⁻¹' B) B from
        ⟨dec, hdec, fun _ => Iff.rfl⟩).mem_SigmaP hB)
  have hN' : ComputableInPolyTime (fun a => 2 * N a + 1) enc encUnary := by polytime
  convert mem_SigmaP_of_exists_length hk hN' hC using 1
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, C, dec]
  constructor
  · rintro ⟨b, hb, hB⟩
    refine ⟨frame (encW b) ++ List.replicate (2 * N a + 1 - (2 * (encW b).length + 1)) false,
      by simp only [List.length_append, length_frame, List.length_replicate]; omega, ?_⟩
    simp only [unframe_frame_append, dropFrame_frame_append, D.decode_enc]
    exact ⟨⟨trivial, hb⟩, hB⟩
  · rintro ⟨w, -, ⟨-, h2⟩, h3⟩
    exact ⟨_, h2, h3⟩

theorem mem_PiP_forall_decoded {k : ℕ} (hk : 1 ≤ k) (D : Decoder encW) {N : α → ℕ}
    (hN : ComputableInPolyTime N enc encUnary) {B : Set (α × β)}
    (hB : B ∈ PiP k (encPair enc encW)) :
    {a | ∀ b, (encW b).length ≤ N a → (a, b) ∈ B} ∈ PiP k enc := by
  have := mem_SigmaP_exists_decoded hk D hN (compl_mem_SigmaP_of_mem_PiP hB)
  convert compl_mem_PiP_of_mem_SigmaP this using 1
  ext a
  simp

end Up
