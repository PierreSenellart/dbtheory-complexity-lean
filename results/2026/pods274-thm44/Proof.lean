import Spec
import Proof.Membership
import Proof.Hard

/-!
# Theorem 4.4: Bag-Set Maximization Decision is NP-complete for non-hierarchical SJF-BCQs

* Membership (Proposition 4.3): `ProofMem.problem_sigmaSODefinable`, a `Σ₁` definition
  guessing the repair and the two injections witnessing the cost and value bounds; the
  well-formedness sentence is conjoined by `SigmaSODefinable.inf_ofSentence`.
* Hardness: the paper's construction (`ProofHard.interp`), with the variables `A`, `B` and
  atoms `R`, `S`, `T` given by non-hierarchicity and every other variable mapped to a fixed
  value (the minimum of the order), applied to the vertex/arc incidence graph of a Clique
  instance; budget `k²`, target `2k(k - 1)`. It is an ordered first-order reduction from
  Clique (`ProofHard.clique_iff_bip`, `ProofHard.holds_iff_bip`), whose images are
  well-formed (`ProofHard.wf_image`).
-/

open DescriptiveComplexity

namespace ProofMain

open ProofHard Spec

/-- The hardness reduction from Clique, for a given non-hierarchy witness. -/
noncomputable def red (q : Problem.Param) (W : Wit q) : Clique ≤ᶠᵒ[≤] problem q where
  Tag := Tg q
  dim := 2
  toInterpretation := interp W
  correct V _ _ _ _ := by
    let _ := Fintype.ofFinite V
    obtain ⟨m, hm⟩ : ∃ m : V, ∀ a, m ≤ a := Finite.exists_min id
    exact clique_iff_bip.trans (holds_iff_bip W (m := m) hm).symm

/-- NP-hardness on well-formed instances. -/
theorem hard (q : Problem.Param) : NP.Hard (wellFormed q ⊓ problem q) := by
  obtain ⟨W⟩ := nonempty_wit q
  exact NP.hard_of_orderedReduction
    ((red q W).withInvariant (wellFormed q) fun V _ _ _ _ =>
      realize_wfSentence.mpr (wf_image W)) clique_NP_hard

end ProofMain

theorem main : MainStatement := fun q =>
  ⟨(ProofMem.problem_sigmaSODefinable q).inf_ofSentence (Spec.wfSentence q), ProofMain.hard q⟩
