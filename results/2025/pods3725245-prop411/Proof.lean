import Spec
import Proof.Main

/-!
# Proof of Proposition 4.11

Gadgets imply hardness: for a reduced language `L` with a gadget, `RES_set(L)` is NP-hard,
by an FO reduction from Vertex Cover (`Proof.reduction`), which encodes a graph with
copies of the gadget (Definition 4.5).
-/

open DescriptiveComplexity

theorem main : MainStatement := fun q =>
  NP.hard_of_foReduction (Proof.reduction q).some vertexCover_NP_hard
