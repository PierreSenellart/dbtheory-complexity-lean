import Proof.Kernel
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Decoding

/-!
# Membership in NP

`WhyMultiplicity_NR[q]` is existential second-order definable for every linear query `q`:
the single block guesses the certificate relations, and the kernel checks `Cert`.
-/

namespace WM

open Spec Problem FirstOrder Language Structure DescriptiveComplexity

theorem holds_iff_exists_rho {q : Param} {A : Type} [(L q).Structure A] [Finite A] :
    Holds q A ↔ ∃ ρ : (blk q).Assignment A, RZ ρ (kernel q) default := by
  rw [holds_iff_chain, holdsChain_iff_cert]
  constructor
  · rintro ⟨Nd, Rt, Lt, Mt, hc⟩
    refine ⟨asg Nd Rt Lt Mt, (rz_kernel _).mpr ?_⟩
    rw [ndOf_asg, rtOf_asg, ltOf_asg, mtOf_asg]
    exact hc
  · rintro ⟨ρ, hρ⟩
    exact ⟨_, _, _, _, (rz_kernel ρ).mp hρ⟩

theorem problem_sigmaSODefinable (q : Param) : SigmaSODefinable 1 (problem q) := by
  refine ⟨[blk q], rfl, kernel q, fun A _ _ _ => ?_⟩
  exact holds_iff_exists_rho

theorem mem_NP (q : Param) : (wellFormed q ⊓ problem q) ∈ NP :=
  (problem_sigmaSODefinable q).inf_ofSentence (wfSentence q)

end WM
