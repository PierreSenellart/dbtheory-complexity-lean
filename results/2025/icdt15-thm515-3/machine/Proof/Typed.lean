import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Quantifiers over decoded certificates in the polynomial hierarchy

Quantifying over objects of a type with a decodable encoding, of encoded length at most a
polynomial-time computable bound, preserves the levels `Σₖ` (existentially) and `Πₖ`
(universally), for `k ≥ 1`. A polynomial-time check with two such quantifiers, `∃ ∀`, gives a
problem in `Σ₂`.
-/

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {α β : Type} {enc : α ↪ List Bool} {encW : β ↪ List Bool}

/-- **Existential quantification over decoded certificates.** -/
theorem mem_SigmaP_of_exists_typed {k : ℕ} (hk : 1 ≤ k) (D : Decoder encW) {N : α → ℕ}
    (hN : ComputableInPolyTime N enc encUnary) {C : Set (α × β)}
    (hC : C ∈ SigmaP k (encPair enc encW)) :
    {a | ∃ b, (encW b).length ≤ N a ∧ (a, b) ∈ C} ∈ SigmaP k enc := by
  classical
  let dec : List Bool → β := fun w => D.decode (unframe w)
  have hdec : ComputableInPolyTime (fun y : α × List Bool => dec y.2) (encPair enc encBits) encW :=
    D.computableInPolyTime.comp (unframe.comp (snd enc encBits))
  let g : α × List Bool → Bool := fun y =>
    decide (frame (encW (dec y.2)) ++ dropFrame y.2 = y.2) &&
      decide ((encW (dec y.2)).length ≤ N y.1)
  have hg : ComputableInPolyTime g (encPair enc encBits) encBool := by
    have h1 : ComputableInPolyTime (fun y : α × List Bool =>
        decide (frame (encW (dec y.2)) ++ dropFrame y.2 = y.2)) (encPair enc encBits) encBool :=
      decide_eq' (bitsAppend ((bitsFrame encW).comp hdec) (dropFrame.comp (snd enc encBits)))
        (snd enc encBits)
    have hl : ComputableInPolyTime (fun y : α × List Bool => (encW (dec y.2)).length)
        (encPair enc encBits) encUnary := (encoding_length encW).comp hdec
    have h2 : ComputableInPolyTime (fun y : α × List Bool =>
        decide ((encW (dec y.2)).length ≤ N y.1)) (encPair enc encBits) encBool := by
      have hN' : ComputableInPolyTime (fun y : α × List Bool => N y.1) (encPair enc encBits)
          encUnary := hN.comp (fst enc encBits)
      fun_prop
    exact bool_and' h1 h2
  let C' : Set (α × List Bool) := {y | g y = true} ∩ (fun y => (y.1, dec y.2)) ⁻¹' C
  have hC' : C' ∈ SigmaP k (encPair enc encBits) := by
    apply inter_mem_SigmaP
    · exact SigmaP_mono (Nat.zero_le k) (P_subset_SigmaP_zero ⟨g, hg, fun _ => Iff.rfl⟩)
    · exact PolyTimeReducible.mem_SigmaP ⟨fun y => (y.1, dec y.2), (fst enc encBits).prod hdec,
        fun _ => Iff.rfl⟩ hC
  have hM : ComputableInPolyTime (fun a => 2 * N a + 1) enc encUnary := by fun_prop
  have := mem_SigmaP_of_exists_length hk hM hC'
  convert this using 1
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, C', g,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨b, hb, hC⟩
    refine ⟨frame (encW b) ++ List.replicate (2 * (N a - (encW b).length)) false, ?_, ?_⟩
    · simp only [List.length_append, length_frame, List.length_replicate]
      omega
    · simp only [dec, unframe_frame_append, dropFrame_frame_append, D.decode_enc]
      exact ⟨⟨trivial, hb⟩, hC⟩
  · rintro ⟨w, -, ⟨-, hb⟩, hC⟩
    exact ⟨dec w, hb, hC⟩

/-- **Universal quantification over decoded certificates.** -/
theorem mem_PiP_of_forall_typed {k : ℕ} (hk : 1 ≤ k) (D : Decoder encW) {N : α → ℕ}
    (hN : ComputableInPolyTime N enc encUnary) {C : Set (α × β)}
    (hC : C ∈ PiP k (encPair enc encW)) :
    {a | ∀ b, (encW b).length ≤ N a → (a, b) ∈ C} ∈ PiP k enc := by
  have h := mem_SigmaP_of_exists_typed hk D hN (compl_mem_SigmaP_of_mem_PiP hC)
  have h' := compl_mem_PiP_of_mem_SigmaP h
  convert h' using 1
  ext a
  simp

/-- **`∃ ∀` over decoded certificates with a polynomial-time check is in `Σ₂`.** -/
theorem mem_SigmaP_two_of_check {β₁ β₂ : Type} {e₁ : β₁ ↪ List Bool} {e₂ : β₂ ↪ List Bool}
    (D₁ : Decoder e₁) (D₂ : Decoder e₂) {check : (α × β₁) × β₂ → Bool}
    (hcheck : ComputableInPolyTime check (encPair (encPair enc e₁) e₂) encBool)
    (p₁ p₂ : Polynomial ℕ) :
    {a | ∃ b₁, (e₁ b₁).length ≤ p₁.eval (enc a).length ∧
      ∀ b₂, (e₂ b₂).length ≤ p₂.eval (enc a).length → check ((a, b₁), b₂) = true} ∈
      SigmaP 2 enc := by
  have hP : {y : (α × β₁) × β₂ | check y = true} ∈ PiP 0 (encPair (encPair enc e₁) e₂) := by
    rw [PiP_zero]; exact ⟨check, hcheck, fun _ => Iff.rfl⟩
  have hN₂ : ComputableInPolyTime (fun y : α × β₁ => p₂.eval (enc y.1).length)
      (encPair enc e₁) encUnary :=
    (unary_eval p₂).comp ((encoding_length enc).comp (fst enc e₁))
  have hinner := mem_PiP_of_forall_typed le_rfl D₂ hN₂ (PiP_subset_PiP_succ 0 hP)
  have hN₁ : ComputableInPolyTime (fun a => p₁.eval (enc a).length) enc encUnary :=
    (unary_eval p₁).comp (encoding_length enc)
  exact mem_SigmaP_of_exists_typed (by norm_num) D₁ hN₁ (PiP_subset_SigmaP_succ 1 hinner)

end Cslib.Complexity
