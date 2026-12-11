import Spec
import Proof.PolyTime

open Turing Turing.MultiTapeTM Cslib.Complexity

theorem main : MainStatement := by
  intro q α encA A hA
  obtain ⟨d, hd⟩ := mem_EXPSPACE_iff.mp hA
  obtain ⟨c₁, c₂, t, k, St, hfin, tm, htm⟩ := hd
  haveI : Fintype St := Fintype.ofFinite St
  classical
  refine ⟨fun a => Proof.redQ tm d (c₁ + c₂) (encA a), ?_, fun a => ?_⟩
  · exact (Proof.pt_redQ tm d (c₁ + c₂)).comp (ComputableInPolyTime.of_eq fun a => rfl)
  · have h := htm a
    have hcorr := Proof.redQ_correct tm d c₁ c₂ (encA a) (indicator A a) h.1 h.2.2
    have hind : indicator A a = true ↔ a ∈ A := by simp [indicator]
    rw [← hind, ← hcorr]
    cases q with
    | crpq =>
      simp only [Set.mem_ofPred_eq, Problem.IsYes, Proof.redQ, List.length_singleton, true_and]
      constructor
      · intro h; exact ⟨fun γ hγ γ' hγ' => by simp at hγ hγ'; rw [hγ, hγ'], h⟩
      · intro h; exact h.2
    | ucrpq =>
      simp only [Set.mem_ofPred_eq, Problem.IsYes, Proof.redQ]
      constructor
      · intro h; exact ⟨fun γ hγ γ' hγ' => by simp at hγ hγ'; rw [hγ, hγ'], h⟩
      · intro h; exact h.2
