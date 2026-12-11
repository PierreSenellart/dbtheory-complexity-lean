import Proof.KeyD

/-!
# Correctness of the gadget

The interpreted structure satisfies `δ₁ ⊆ γ₂` exactly when the quantified
formula `∀ X ∃ Y φ` is true.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

namespace PQ

open PF PF.Gadget

theorem key (A : Type) [(Language.qbf 2).Structure A] [LinearOrder A] [Finite A] [Nonempty A] :
    QBFPi 2 A ↔ ContainedE G A :=
  ⟨toContained, toQBF⟩

end PQ
