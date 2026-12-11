import Spec
import Proof.FO.Main
import Proof.Hardness

/-!
# Theorem 3.4 (2): `WhyMinimal_PT[LDat]` is NL-complete in data complexity

* Membership (`WM.FO.mem_NL`): for every class of proof trees and every linear Datalog query,
  the yes-instances are characterized by derivability (Lemma 4.3 with Proposition 4.1,
  `WM.inWhyMin_iff`), expressed by one FO(TC) sentence over the word structure of the encoding;
  FO(TC) model checking is in NL and the word structure is computed in logarithmic space.
* Hardness (`WM.Hard.logSpaceHard`): directed reachability reduces in logarithmic space to
  `WhyMinimal_PT[Q⋆]` for a fixed linear query `Q⋆` whose proof trees all use the whole
  database (Lemmas 4.4 and 4.5 of the paper, specialized to reachability).
-/

theorem main : MainStatement :=
  ⟨fun q => WM.FO.mem_NL q, fun c => ⟨WM.Hard.param c, rfl, WM.Hard.logSpaceHard c⟩⟩
