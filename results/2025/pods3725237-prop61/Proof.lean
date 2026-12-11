import Spec
import Proof.Main

/-- **Proposition 6.1**: for the alphabet with 8 letters, containment of `x –K→ y` in
`⋀_j x –L_j→ y`, restricted by conditions (1) and (2), is ExpSpace-hard on well-formed
structures. The reduction is from the complement of tiling a wide corridor. -/
theorem main : MainStatement := main_aux
