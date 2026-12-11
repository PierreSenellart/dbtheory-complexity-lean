import Spec
import Proof.Poly
import Proof.Correct

/-!
# Proof of Proposition 5

`LearningTreeTransformations` (decision version, `s = 1`, binary trees over a binary alphabet)
is NP-hard, by a polynomial-time reduction from `VertexCover` following the paper's proof
(Proposition 5 and Appendix A.1): one example pair per edge `{u, v}`, whose target is a marker
tree recording `u` and `v` and whose source contains copies of that marker tree at the positions
of `u` and `v`; the transformations `ρ_j` select the copy at position `j`.
-/

open Cslib.Complexity

theorem main : MainStatement :=
  VertexCover_npHard.trans ⟨Proof.red, Proof.red_polyTime, fun x => Proof.red_correct x⟩
