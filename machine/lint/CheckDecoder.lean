import Spec
example : ∀ i : Problem.Instance, Spec.dec (Spec.enc i) = some i := Spec.dec_enc
-- The decoder must be a computation: this definition is compiled, which fails
-- if it is noncomputable.
def checkDecoderComputable : List Bool → Option Problem.Instance := fun w => Spec.dec w
#print axioms Spec.dec_enc
