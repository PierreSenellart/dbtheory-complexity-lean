import Proof.R1Bwd

/-!
# Reduction 1: the wide tiling reduces to PHP
-/

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity

/-- **Reduction 1**: tiling a wide square reduces to the product-homomorphism
problem. -/
noncomputable def tiling_reduction : WideTiling ≤ᶠᵒ[≤] PHP where
  Tag := T1
  dim := 2
  toInterpretation := interp1
  correct := fun A _ _ _ _ => by
    letI := Fintype.ofFinite A
    exact ⟨php_of_wideTiling, wideTiling_of_php⟩

end Gen
