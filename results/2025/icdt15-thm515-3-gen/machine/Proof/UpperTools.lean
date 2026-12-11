import Spec
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Complexity.Classes.PH.BoundedConjunction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Tactic.PolyTime

/-!
# Quantifying over structured witnesses in the polynomial hierarchy
-/

namespace Upper

open Turing.MultiTapeTM Cslib.Complexity

variable {α β : Type} {enc : α ↪ List Bool} {encW : β ↪ List Bool}

/-- `Σₖ` (`k ≥ 1`) is closed under existential quantification over values with a decoder,
provided that whenever a witness exists, a polynomially small one exists. -/
theorem mem_SigmaP_of_exists_value {k : ℕ} (hk : 1 ≤ k) (D : Decoder encW) {C : Set (α × β)}
    (hC : C ∈ SigmaP k (encPair enc encW)) (p : Polynomial ℕ)
    (hsmall : ∀ a b, (a, b) ∈ C → ∃ b', (a, b') ∈ C ∧ (encW b').length ≤ p.eval (enc a).length) :
    {a | ∃ b, (a, b) ∈ C} ∈ SigmaP k enc := by
  let C' : Set (α × List Bool) := {y | (y.1, D.decode (unframe y.2)) ∈ C}
  have hred : PolyTimeReducible (encPair enc encBits) (encPair enc encW) C' C :=
    ⟨fun y => (y.1, D.decode (unframe y.2)),
      (ComputableInPolyTime.fst _ _).prod
        (D.computableInPolyTime.comp (ComputableInPolyTime.unframe.comp
          (ComputableInPolyTime.snd _ _))), fun _ => Iff.rfl⟩
  have hC' : C' ∈ SigmaP k (encPair enc encBits) := hred.mem_SigmaP hC
  let P : Polynomial ℕ := 2 * p + 1
  convert mem_SigmaP_of_exists hk hC' P using 1
  ext a
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨b', hb', hlen⟩ := hsmall a b hb
    refine ⟨frame (encW b') ++ List.replicate (P.eval (enc a).length -
      (2 * (encW b').length + 1)) false, ?_, ?_⟩
    · simp only [List.length_append, length_frame, List.length_replicate, P,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one]
      omega
    · show (a, D.decode (unframe _)) ∈ C
      rw [unframe_frame_append, D.decode_enc]
      exact hb'
  · rintro ⟨w, -, hw⟩
    exact ⟨_, hw⟩

/-- `Πₖ` (`k ≥ 1`) is closed under universal quantification over values with a decoder,
provided that whenever a counterexample exists, a polynomially small one exists. -/
theorem mem_PiP_of_forall_value {k : ℕ} (hk : 1 ≤ k) (D : Decoder encW) {C : Set (α × β)}
    (hC : C ∈ PiP k (encPair enc encW)) (p : Polynomial ℕ)
    (hsmall : ∀ a b, (a, b) ∉ C → ∃ b', (a, b') ∉ C ∧ (encW b').length ≤ p.eval (enc a).length) :
    {a | ∀ b, (a, b) ∈ C} ∈ PiP k enc := by
  have h := mem_SigmaP_of_exists_value hk D (compl_mem_SigmaP_of_mem_PiP hC) p hsmall
  have := compl_mem_PiP_of_mem_SigmaP h
  convert this using 1
  ext a
  simp

/-- Problems decided in polynomial time are in every level. -/
theorem mem_SigmaP_of_decide (k : ℕ) {A : Set α} (f : α → Bool)
    (hf : ComputableInPolyTime f enc encBool) (hA : ∀ a, a ∈ A ↔ f a = true) :
    A ∈ SigmaP k enc := by
  have h0 : A ∈ SigmaP 0 enc := by rw [SigmaP_zero]; exact ⟨f, hf, hA⟩
  exact SigmaP_mono (Nat.zero_le k) h0

theorem mem_PiP_of_decide (k : ℕ) {A : Set α} (f : α → Bool)
    (hf : ComputableInPolyTime f enc encBool) (hA : ∀ a, a ∈ A ↔ f a = true) :
    A ∈ PiP k enc := by
  have h0 : A ∈ PiP 0 enc := by rw [PiP_zero]; exact ⟨f, hf, hA⟩
  exact PiP_mono (Nat.zero_le k) h0

theorem SigmaP_le {k l : ℕ} (h : k ≤ l) {A : Set α} (hA : A ∈ SigmaP k enc) : A ∈ SigmaP l enc :=
  SigmaP_mono h hA

theorem PiP_le {k l : ℕ} (h : k ≤ l) {A : Set α} (hA : A ∈ PiP k enc) : A ∈ PiP l enc :=
  PiP_mono h hA

/-- `Σₖ ⊆ Πₖ₊₁`. -/
theorem PiP_of_SigmaP {k l : ℕ} (h : k + 1 ≤ l) {A : Set α} (hA : A ∈ SigmaP k enc) :
    A ∈ PiP l enc :=
  PiP_mono h (SigmaP_subset_PiP_succ k hA)

/-- `Πₖ ⊆ Σₖ₊₁`. -/
theorem SigmaP_of_PiP {k l : ℕ} (h : k + 1 ≤ l) {A : Set α} (hA : A ∈ PiP k enc) :
    A ∈ SigmaP l enc :=
  SigmaP_mono h (PiP_subset_SigmaP_succ k hA)

/-- Pull back membership along a polynomial-time map. -/
theorem SigmaP_preimage {k : ℕ} {encB : β ↪ List Bool} {B : Set β} (f : α → β)
    (hf : ComputableInPolyTime f enc encB) (hB : B ∈ SigmaP k encB) {A : Set α}
    (hA : ∀ a, a ∈ A ↔ f a ∈ B) : A ∈ SigmaP k enc :=
  PolyTimeReducible.mem_SigmaP ⟨f, hf, hA⟩ hB

theorem PiP_preimage {k : ℕ} {encB : β ↪ List Bool} {B : Set β} (f : α → β)
    (hf : ComputableInPolyTime f enc encB) (hB : B ∈ PiP k encB) {A : Set α}
    (hA : ∀ a, a ∈ A ↔ f a ∈ B) : A ∈ PiP k enc :=
  PolyTimeReducible.mem_PiP ⟨f, hf, hA⟩ hB

end Upper
