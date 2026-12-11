import Proof.UpDefs

open Turing.MultiTapeTM Cslib.Complexity Problem

namespace Up

def M1 (p : Instance × List Bool) : ℕ := (vs p.1.q1).length * (vs p.1.q1).length
def M2 (p : Instance × List Bool) : ℕ := (vs p.1.q2).length * (vs p.1.q2).length

theorem M1_pt : ComputableInPolyTime M1 (encPair Spec.enc encBits) encUnary := by
  unfold M1; fun_prop
theorem M2_pt : ComputableInPolyTime M2 (encPair Spec.enc encBits) encUnary := by
  unfold M2; fun_prop

/-- The existential certificates accepted by the verifier. -/
def Acc (a : Instance) (w : List Bool) : Prop :=
  V0 (a, w) = true ∧ (∀ u : List Bool, u.length = M1 (a, w) → K1 ((a, w), u) = true) ∧
    (∀ u : List Bool, u.length = M2 (a, w) → K2 ((a, w), u) = true)

theorem P_sub_PiP1 {α : Type} {enc : α ↪ List Bool} {A : Set α} (h : A ∈ P enc) : A ∈ PiP 1 enc :=
  PiP_mono (Nat.zero_le 1) (show A ∈ PiP 0 enc by rw [PiP_zero]; exact h)

theorem sigma2_of (hiff : ∀ a, IsYes a ↔ ∃ w : List Bool, w.length = NN a ∧ Acc a w) :
    {i | IsYes i} ∈ SigmaP 2 Spec.enc := by
  have hB0 : {p : Instance × List Bool | V0 p = true} ∈ PiP 1 (encPair Spec.enc encBits) :=
    P_sub_PiP1 ⟨V0, V0_pt, fun _ => Iff.rfl⟩
  have hK1 : {y : (Instance × List Bool) × List Bool | K1 y = true} ∈
      PiP 1 (encPair (encPair Spec.enc encBits) encBits) := P_sub_PiP1 ⟨K1, K1_pt, fun _ => Iff.rfl⟩
  have hK2 : {y : (Instance × List Bool) × List Bool | K2 y = true} ∈
      PiP 1 (encPair (encPair Spec.enc encBits) encBits) := P_sub_PiP1 ⟨K2, K2_pt, fun _ => Iff.rfl⟩
  have hB1 := mem_PiP_of_forall_length (k := 1) le_rfl M1_pt hK1
  have hB2 := mem_PiP_of_forall_length (k := 1) le_rfl M2_pt hK2
  have hB := PiP_subset_SigmaP_succ 1 (inter_mem_PiP (inter_mem_PiP hB0 hB1) hB2)
  have := mem_SigmaP_of_exists_length (k := 2) (by norm_num) NN_pt hB
  convert this using 1
  ext a
  rw [Set.mem_ofPred_eq, hiff a]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Acc, and_assoc]

end Up
