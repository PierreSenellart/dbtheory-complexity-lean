import Spec
import Proof.NP
import Proof.RedCorrect

/-!
# Proposition 9: MinNodeMaxFlow is NP-complete

* Membership in NP (`MNMF.mem_NP`): a certificate is an integral flow together with an `s`–`t`
  cut whose capacity equals the value of the flow (`Proof/Verifier.lean`, `Proof/Basic.lean`).
  Every yes-instance has such a certificate whose flow activates no more nodes than a given
  maximum flow (`Proof/Complete.lean`), obtained from the integral max-flow min-cut theorem of
  the library applied to auxiliary integral networks (`Proof/Net.lean`, `Proof/Cut.lean`).
* NP-hardness (`MNMF.reduction`): the reduction from Vertex Cover of Appendix B of the paper
  (`Proof/Reduction.lean`, `Proof/RedFacts.lean`, `Proof/RedFlow.lean`, `Proof/RedCorrect.lean`).
-/

theorem main : MainStatement :=
  ⟨MNMF.mem_NP, Cslib.Complexity.VertexCover_npHard.trans MNMF.reduction⟩
