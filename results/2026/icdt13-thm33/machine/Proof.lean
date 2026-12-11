import Spec
import Proof.Membership
import Proof.Hardness

/-!
# Theorem 3.3: the data complexity of restrictor-free GQL evaluation is NL-complete

* Membership (`Proof.isYes_mem_NL`): following the paper (Lemma 1 and Theorem 3.3), every fixed
  restrictor-free query is translated into an FO(TC) sentence (`Proof.phiQ`), evaluated on the
  word structure of the encoded instance; FO(TC) model checking is in `NL`
  (`Cslib.Logic.FO.Ordered.TCDefinable.encodedLanguage_mem_NL`) and the word structure is written
  in logarithmic space (`Proof.computableInLogSpace_wordStruct`).
* Hardness (`Proof.reach_logSpaceHard`): directed reachability reduces in logarithmic space to
  the evaluation of the query `(x) (-->)^{0..∞} (y)` returning `x, y`.
-/

theorem main : MainStatement :=
  ⟨Proof.isYes_mem_NL, ⟨Proof.reachParam, Proof.reach_logSpaceHard⟩⟩
