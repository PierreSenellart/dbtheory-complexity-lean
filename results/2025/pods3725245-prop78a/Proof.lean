import Spec
import Proof.Reduction

/-!
# Proposition 7.8 (first language): `RES_set(abcd|be|ef)` is NP-hard

Following the paper (Proposition 4.11 with the gadget of Figure 15 of the full
version), Vertex Cover reduces to `RES_set(abcd|be|ef)` by gluing one copy of
the gadget per edge (`Proof.reduction`, a first-order reduction); Vertex Cover
is NP-hard in the library (`DescriptiveComplexity.vertexCover_NP_hard`).
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  NP.hard_of_foReduction Proof.reduction vertexCover_NP_hard
